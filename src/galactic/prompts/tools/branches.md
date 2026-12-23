Look for independent subtasks early, even when all seats are busy.
For sequential loops, define the exit facts needed by the next loop early.
Consider delegating the later phase while you prove the first.
Check `["resources"]`. Send a new `fork` only when `resources.idle > 0`, `depth < max_fork_depth`
and the shared budget allows. If no seat is free, keep working on your draft.

You do not need to be blocked before forking. Delegate a substantial
independent lemma or an alternative proof route. Avoid trivial forks, duplicate
work and unnecessary waiting. Give the child one target with its assumptions
and expected result, for example
`["fork","t-001","Prove and check a bound showing x + y < 512 given x <= 255 and y <= 255."]`.
The child inherits your session and draft. Use the returned `prefix` for its
new declarations. Each level appends the branch number, e.g.
`w001_` → `w001_1001_` → `w001_1001_1002_`. Preserve existing names.

Continue independent work. A fork can queue if another Worker takes the seat.
Use `["children"]` for status or `["cancel","worker-1001"]` to stop a branch.
Call `["join"]` when you need results. A wait automatically closes this turn
and releases your seat. Galactic resumes your session when the children finish.

Inspect returned candidates in `checkouts/`. Use
`["adopt","worker-1001","w001_1001_bound"]` to check and merge selected
private declarations. List dependencies too. Omit names only to replace
an unchanged draft. Check the combined caller before submitting.

If assigned a helper goal, work only on that goal in your private copy.
Keep inherited declarations. Use your branch prefix for new declarations.
You may fork. Check your result and end the turn to return a candidate.
Never submit or report progress from a helper branch.

Append a saved version to fork an earlier draft. After a long queue delay
review resources.confirm_forks before joining. Use `["confirm","worker-1001"]`
to send the current draft and latest completed message or cancel the offer.

Short calls can go directly in the shell, e.g.
`airr galactic request '["check","t-001"]'`. Use this exact spacing for
check, test, submit, history, read or draft with one assigned task ID, or
for resources, children and join without arguments. Use the airr tool or
request.json for free text and edits.
