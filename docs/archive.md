# Research archive

[Overview](../README.md) · [Research guide](README.md) · [Verification](verification.md)

The repository preserves source history alongside the current paper and formal
results. The [core theorem index](core-theorems.md) is the current GRG proof entry
point; the directories below provide provenance and supporting material.

| Directory | Purpose |
| --- | --- |
| [Current GRG v1.1 editorial refinement](../sources/GRG-v1.1/05_Final_Editorial/) | Regenerated PDF, authoritative LaTeX, Markdown, vector diagrams and justified change log |
| [Supplied v1.1 manuscript](../sources/GRG-v1.1/01_Final_Manuscript/) | Unchanged incoming PDF/source, original editorial verification and v0.15 atlas |
| [Complete v1.1 handoff](../archives/GRG_Complete_Final_Handoff_v1.1.zip) | Original supplied archive, preserved unchanged |
| [v1.1 source bundle](../sources/GRG-v1.1/) | All handoff material, previous update packages and continuation records |
| [GRG v0.15 checkpoint](../sources/GRG-v0.15/01_Current/) | Preserved v0.15 manuscript, atlas, dependency maps, and source records |
| [Underlying sources and checks](../sources/GRG-v0.15/02_Sources_and_Checks/) | Recovered mathematical sources and original verification scripts |
| [GRG version history](../sources/GRG-v0.15/03_Version_History/) | Earlier editions and pass notes |
| [Original handover](../archives/GRG_Complete_PC_Handover_v0.15.zip) | The unchanged source archive supplied for the formalization |
| [Original reading material](../originals/) | Preserved manuscript reading files |
| [Related reading copies](../reading/) | Paper and companion reading editions |
| [Project records](../project-records/) | Claim correspondence, source identities, and editorial change records |
| [Verification evidence](../verification/) | Dated receipts, computational outputs, PDF builds, and checkpoints |
| [Experiments](../experiments/) | Historical exploratory proof files |
| [Packaging](../packaging/) | Initial snapshot inventory and original workspace README |

Original handover instructions describe the material at intake, before the core
formalization was added. Their historical status and wording are preserved.
Older reading notes use Obsidian-style links; current navigation uses the standard
Markdown guides in this directory.

Historical scripts and PDF tools may refer to the original machine's paths or
write manuscript outputs. Their headers and recorded environments describe how
they were used. The [verification guide](verification.md) identifies the current
Lean commands and distinguishes those checks from archived computations.

The update installers inside the v1.1 handoff are archived provenance: their
manuscript pins still select v1.0. They were not run over the current repository.
The [v1.1 update record](grg-v1.1.md) and its source map select the exact v1.1 files
and record the applied T3 addition. Use the current build commands, rather than
applying the old packages sequentially.
