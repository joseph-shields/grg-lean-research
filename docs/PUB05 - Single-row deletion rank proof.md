# PUB05 — deleting one scalar measurement

**Status: Lean checked for every labeled row of the source fifteen-mean design.** Removing any one scalar measurement leaves rank fourteen and a one-dimensional kernel. Distinct physical states can agree on all fourteen retained means.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Explicit fifteen-mean inverse proof|Full inverse and scalar minimum]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## Source and deleted-row map

The supporting statement is “every scalar deletion leaves rank fourteen” in the supplement result table, `sources/PUB05/source/supplement.tex`, line 33. The full matrix $M\in\mathbb R^{15\times15}$ is bound to the actual source measurement schedule and has the checked inverse $K=M^{-1}$.

Fix any removed row $i\in\{0,\ldots,14\}$. Let $D_i$ retain the other fourteen rows in their original order. The remaining coefficient map is

$$
F_i(v)=D_iMv.
$$

Lean labels the retained rows by `Fin.succAbove`. Thus one theorem covers all fifteen deletion choices with the exact original row order.

## Constructing every retained mean vector

Take an arbitrary $z\in\mathbb R^{14}$. Insert zero at the omitted position to obtain $\widetilde z\in\mathbb R^{15}$. Then $D_i\widetilde z=z$. Choose

$$
v=K\widetilde z.
$$

Because $MK=I$,

$$
F_i(v)=D_iMK\widetilde z=D_i\widetilde z=z.
$$

This is an explicit right inverse. The retained linear map is onto $\mathbb R^{14}$, so its rank is exactly fourteen. Rank–nullity gives

$$
\dim\ker F_i=15-14=1.
$$

The rank concerns the unrestricted real coefficient map. It does not assert that every arbitrary fourteen-vector is physically admissible.

## Binding the result to physical readout

For every positive trace-one source matrix $\rho$, the retained actual physical means equal $F_i(v(\rho))$. This uses the checked unitary history and exact matrix correspondence from the full inverse proof.

The checked scalar lower-bound theorem supplies distinct positive trace-one matrices agreeing under any linear map to fewer than fifteen real means. Applied to this same $F_i$, it yields distinct physical matrices agreeing on the fourteen retained actual means. Their ambiguity is therefore present within physical states.

## Formal evidence and scope

The source is `Continuance/SpinReadout/RowDeletion.lean`. `source_deleted_measurement_right_inverse` proves the explicit construction; `source_row_deletion_rank_fourteen` is the registered rank theorem. `source_row_deletion_kernel_one`, `source_deleted_physical_schedule` and `source_row_deletion_physical_noninjective` supply the kernel dimension and physical interpretation.

This result deletes one scalar row of the fixed source design. Robustness to arbitrary missing data, altered controls or nonlinear additional observables requires a separately stated result. No numerical rank threshold or simulation is used in the proof.
