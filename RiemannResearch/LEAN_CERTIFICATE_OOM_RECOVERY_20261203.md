# Lean certificate OOM recovery

December 3, 2026. The source refactor was published at
[`75228bf0`](https://github.com/Cnoack3/RiemannResearch/commit/75228bf058d42ff60395f018f003eb2108925a0f).

An invocation can end as `Interrupted` even when the underlying failure is a
remote executor running out of memory. In BuildBuddy, open **Executions** and
inspect the failing `LeanOlean` action and its attempts. Repeated
`UNAVAILABLE: task process or child process killed by oom killer` on distinct
executor hosts is evidence about the remote action. Use the WSL kernel and
service logs separately to diagnose a local kill.

The December 2
[rank-50 failure](https://app.buildbuddy.io/invocation/545ccab3-59a8-4309-ac07-065560461a91#execution)
reported four remote OOM attempts before the build ended at 2,400 seconds.
The [split rank-50 build](https://app.buildbuddy.io/invocation/85eb1fc4-ce2e-4acb-96ce-6e61a67a3ea8)
then passed with actual remote actions. The conductor-124 integer certificate
uses eight independent kernel-checked batches. Its
[focused rerun](https://app.buildbuddy.io/invocation/be606bc4-3dc2-4c26-9514-8974861de699)
ran ten remote actions, and the [full publication build](https://app.buildbuddy.io/invocation/8d670fcd-19fb-432f-87b5-01ea5434adf4)
passed with 62 remote actions.

For a repeated OOM in one certificate action, give each bounded chunk its own
Lean module and named exact equality. Make the parent theorem combine those
equalities rather than re-evaluate the enumeration. Reuse the same named proof
when several public theorems need an identical check. Keep the public statements
and exact arithmetic intact. Check the affected target first, confirm that
changed actions actually ran remotely, and then use the full publication
checkpoint. A cache hit alone does not measure the repaired action's memory use.
Increasing the local Java heap or timeout does not give a remote action more
memory.
