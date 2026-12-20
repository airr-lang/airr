"""Jupyter transport shared by the standalone Rust REPL and the AirR compiler."""

import argparse
import atexit
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading

from ipykernel.kernelapp import IPKernelApp
from ipykernel.kernelbase import Kernel
from jupyter_client.kernelspec import KernelSpecManager

LANGUAGES = {
    "rust": ("Rust", ".rs", "text/x-rust"),
    "airr": ("AirR", ".airr", "text/x-airr"),
}
AIRR_BACKENDS = {"bun": "Bun"}


class ReplKernel(Kernel):
    implementation = "repl-jupyter"
    implementation_version = "0.1.0"
    command = ()
    process = None
    lost = False
    active = None

    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        self.lock = threading.Lock()
        self.diagnostics = tempfile.TemporaryFile()
        atexit.register(self.close)

    def close(self):
        with self.lock:
            process = self.process
            if process is None:
                return
            self.process = None
            if process.poll() is None:
                if self.active is None:
                    process.stdin.close()
                try:
                    process.wait(timeout=0.1 if self.active else 2)
                except subprocess.TimeoutExpired:
                    self.terminate_group(process)
                    process.wait()
            process.stdin.close()
            process.stdout.close()

    @staticmethod
    def terminate_group(process):
        # The child has a dedicated session. Include rustc, Cargo and the worker.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def _send_interrupt_children(self):
        # Called by ipykernel's control thread while the shell is evaluating.
        with self.lock:
            if self.active is not None and self.process is not None:
                try:
                    os.killpg(self.process.pid, signal.SIGINT)
                except ProcessLookupError:
                    return
                guard = threading.Timer(3, self.force_interrupt, (self.active,))
                guard.daemon = True
                guard.start()

    def force_interrupt(self, request):
        with self.lock:
            if self.active is request and self.process is not None:
                self.lost = True
                self.terminate_group(self.process)

    def do_shutdown(self, restart):
        self.close()
        return super().do_shutdown(restart)

    def request(self, code):
        if self.lost:
            return {"error": "Session lost. Restart the kernel.", "lost": True}
        with self.lock:
            offset = self.diagnostics.tell()
            if self.process is None:
                self.process = subprocess.Popen(
                    self.command,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=self.diagnostics,
                    start_new_session=True,
                )
            process = self.process
            self.active = object()
        try:
            process.stdin.write((json.dumps(code, ensure_ascii=False) + "\n").encode())
            process.stdin.flush()
            line = process.stdout.readline()
            if not line:
                raise EOFError("REPL process stopped")
            response = json.loads(line)
            self.lost |= bool(response.get("lost"))
            if self.lost:
                # Only a fresh kernel can send more requests after session loss.
                reason = response["error"].removesuffix(", use :reset")
                response["error"] = reason + ". Restart the kernel."
        except (OSError, EOFError, ValueError) as exc:
            self.lost = True
            response = {"error": f"{exc}. Restart the kernel.", "lost": True}
        finally:
            with self.lock:
                self.active = None
        # Compiler warnings are separate from the worker's stderr.
        self.diagnostics.seek(offset)
        warnings = self.diagnostics.read().decode(errors="replace")
        response["stderr"] = warnings + response.get("stderr", "")
        return response

    def do_complete(self, code, cursor_pos):
        cursor = len(code) if cursor_pos is None else cursor_pos
        response = {}
        if self.language_info["name"] == "airr" and not self.lost:
            try:
                response = self.request({"complete": code[:cursor]})
            except OSError:
                # Completion is optional. Report launch errors on execute.
                pass
        return {
            "status": "ok",
            "matches": response.get("matches", []),
            "cursor_start": response.get("cursor_start", cursor),
            "cursor_end": cursor,
            "metadata": {},
        }

    def do_execute(
        self,
        code,
        silent,
        store_history=True,
        user_expressions=None,
        allow_stdin=False,
        *,
        cell_meta=None,
        cell_id=None,
    ):
        def publish(kind, content):
            if not silent:
                self.send_response(self.iopub_socket, kind, content, channel="shell")

        try:
            response = self.request(code) if code.strip() else {}
        except OSError as exc:
            response = {"error": str(exc)}
        for stream in ("stdout", "stderr"):
            if response.get(stream):
                publish("stream", {"name": stream, "text": response[stream]})
        count = self.execution_count
        if response.get("error"):
            message = response["error"]
            error = {
                "ename": "SessionLost" if response.get("lost") else "ReplError",
                "evalue": message,
                "traceback": message.splitlines(),
            }
            publish("error", error)
            return dict(error, status="error", execution_count=count)
        if response.get("result") is not None:
            data = {"text/plain": response["result"]}
            if response.get("html") is not None:
                data["text/html"] = response["html"]
            publish(
                "execute_result",
                {
                    "execution_count": count,
                    "data": data,
                    "metadata": {},
                },
            )
        return {
            "status": "ok",
            "execution_count": count,
            "payload": [],
            "user_expressions": {},
        }


def backend_options(args):
    if args.backend:
        yield f"--backend={args.backend}"
    for flag in (
        "offline",
        "no_rc",
        "toolchain",
        "profile",
        "cache_dir",
        "manifest_path",
        "package",
    ):
        value = getattr(args, flag)
        if value:
            yield "--" + flag.replace("_", "-")
            if value is not True:
                yield str(value.resolve() if isinstance(value, Path) else value)


def kernel_label(language, backend):
    label = LANGUAGES[language][0] + " REPL"
    return f"{label} ({AIRR_BACKENDS[backend]})" if backend else label


def install(args):
    manager = KernelSpecManager()
    languages = [args.language] if args.language else LANGUAGES
    for language in languages:
        executable = args.rust_repl if language == "rust" else args.airr
        path = shutil.which(executable)
        if not path:
            raise SystemExit(f"Cannot find {executable}. Build it or specify its path.")
        name = f"{language}-repl"
        if args.backend:
            # Check the selected compiler before replacing an existing spec.
            probe = subprocess.run(
                [path, "repl", f"--backend={args.backend}", "--help"],
                capture_output=True,
                text=True,
            )
            if probe.returncode:
                raise SystemExit(probe.stderr.strip() or "Unsupported REPL backend")
            name = f"{language}-{args.backend}-repl"
        directory = (
            args.prefix.resolve() / "share/jupyter/kernels"
            if args.prefix
            else Path(manager.user_kernel_dir)
        ) / name
        # KernelSpecManager replaces the entire destination directory. Its
        # search path can point to a different prefix with the same name.
        if directory.exists() or directory.is_symlink():
            spec_file = directory / "kernel.json"
            if (
                directory.is_symlink()
                or not spec_file.is_file()
                or "repl-jupyter"
                not in json.loads(spec_file.read_text()).get("metadata", {})
                or any(
                    p.name not in {"kernel.json", "kernel.py"}
                    for p in directory.iterdir()
                )
            ):
                raise SystemExit(
                    f"Refusing to overwrite unrelated files in {directory}"
                )
        argv = [
            sys.executable,
            "-I",
            str(directory / "kernel.py"),
            "start",
            "--language",
            language,
            "--executable",
            str(Path(path).resolve()),
            "--connection-file",
            "{connection_file}",
            *backend_options(args),
        ]
        spec = {
            "argv": argv,
            "display_name": kernel_label(language, args.backend),
            "language": language,
            "interrupt_mode": "message",
            "metadata": {
                "repl-jupyter": {"version": ReplKernel.implementation_version}
            },
        }
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copyfile(__file__, Path(tmp) / "kernel.py")
            (Path(tmp) / "kernel.json").write_text(json.dumps(spec, indent=2) + "\n")
            directory = manager.install_kernel_spec(
                tmp, kernel_name=name, user=not args.prefix, prefix=args.prefix
            )
        print(f"{name} installed in {directory}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    register = commands.add_parser("install")
    register.add_argument("--prefix", type=Path)
    register.add_argument("--rust-repl", default="rust-repl")
    register.add_argument("--airr", default="airr")
    start = commands.add_parser("start")
    start.add_argument("--connection-file", required=True)
    start.add_argument("--executable", required=True)
    for cmd in (register, start):
        cmd.add_argument("--language", choices=LANGUAGES, required=cmd is start)
        cmd.set_defaults(backend=None)
        if AIRR_BACKENDS:
            cmd.add_argument("--backend", choices=AIRR_BACKENDS, help="AirR REPL backend")
        cmd.add_argument("--offline", action="store_true")
        cmd.add_argument("--no-rc", action="store_true")
        cmd.add_argument("--toolchain")
        cmd.add_argument("--profile", choices=("debug", "release"))
        cmd.add_argument("--cache-dir", type=Path)
        cmd.add_argument("--manifest-path", type=Path)
        cmd.add_argument("--package")
    args = parser.parse_args()
    if args.backend:
        if args.language == "rust":
            parser.error("--backend requires the AirR kernel")
        args.language = "airr"
    if args.action == "install":
        return install(args)
    _, suffix, mime = LANGUAGES[args.language]
    command = [args.executable]
    if args.language == "airr":
        command.append("repl")
    command.append("--notebook")
    command.extend(backend_options(args))
    ReplKernel.command = command
    ReplKernel.banner = kernel_label(args.language, args.backend)
    ReplKernel.language_info = {
        "name": args.language,
        "file_extension": suffix,
        "mimetype": mime,
        "version": "",
        "codemirror_mode": args.language,
    }
    IPKernelApp.launch_instance(
        argv=["-f", args.connection_file], kernel_class=ReplKernel
    )


if __name__ == "__main__":
    main()
