import KempeClawFreeProofs.Protected.Source.OR2009.Reach

/-! # The Protected Replacement of the OR Vertices

The replacement follows Hearn and Demaine (2009).

`OR2009.graph` replaces every OR vertex by the explicit thirteen-vertex gadget.
`OR2009.reduction` preserves and reflects reachability between canonical endpoints.
`OR2009.reachable_iff_with` allows arbitrary independent legal intermediate choices,
completed at both endpoints by the same fixed paired-converter pattern.
-/
