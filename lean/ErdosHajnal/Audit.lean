import ErdosHajnal.Main

/-! Prints the statements, the definitions behind them, and the axioms. -/

open ErdosHajnal

#check (directedTheorem : DirectedTheorem)
#check (multicolourTheorem : MulticolourTheorem)
#print DiGraph
#print DiGraph.IsOriented
#print DiGraph.IsTournament
#print DiGraph.IsTransitive
#print DiGraph.Contains
#print DiGraph.IsAcyclicOn
#print DirectedTheorem
#print EdgeColouring
#print EdgeColouring.Contains
#print EdgeColouring.MissesColour
#print EdgeColouring.HasRainbowTriangle
#print EdgeColouring.HasDoublePath
#print MulticolourTheorem
#check @hostTheorem
#print Labelling
#print Labelling.IsTriangleFree
#print Labelling.IsFull
#print Labelling.HasHomogeneous
#print axioms directedTheorem
#print axioms multicolourTheorem
#print axioms hostTheorem
