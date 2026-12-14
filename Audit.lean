module

public import WhiteheadDirect

/-! Inspect the definitions, theorem statements and axiom dependencies
of the main results with `lake env lean Audit.lean`. -/

@[expose] public section

#print CyclicTowers.Topology.DimLETwo
#print CyclicTowers.Topology.Aspherical
#print CyclicTowers.Topology.LocallyIndicable
#print WhiteheadDirect.RationalAbelianization
#print WhiteheadDirect.NullMaps
#print WhiteheadDirect.DirectTheorem

#check WhiteheadDirect.whitehead
#check WhiteheadDirect.aspherical_subcomplex
#check WhiteheadDirect.piTwo_subcomplex
#check WhiteheadDirect.corollaryB
#check WhiteheadDirect.theoremA
#check WhiteheadDirect.directTheorem
#check IdentitySystem.identity_injective
#check IdentitySystem.identity_solvable

#print axioms WhiteheadDirect.whitehead
#print axioms WhiteheadDirect.aspherical_subcomplex
#print axioms WhiteheadDirect.piTwo_subcomplex
#print axioms WhiteheadDirect.corollaryB
#print axioms WhiteheadDirect.theoremA
#print axioms WhiteheadDirect.directTheorem
#print axioms IdentitySystem.identity_injective
#print axioms IdentitySystem.identity_solvable
