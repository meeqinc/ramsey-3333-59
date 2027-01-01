import LeapsInBounds.Statements.MulticolorRamsey
import LeapsInBounds.Statements.Schur
import Registry60
theorem ramsey60 : LeapsInBounds.MulticolorRamsey.UpperBound 4 60 := Schur.registryRamsey
theorem schur12433 : LeapsInBounds.Schur.UpperBound 7 12433 := Schur.registrySchur
#print axioms ramsey60
#print axioms schur12433
