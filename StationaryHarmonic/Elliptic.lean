import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Elliptic.Walk
import StationaryHarmonic.Elliptic.Crossing
import StationaryHarmonic.Elliptic.Hitting
import StationaryHarmonic.Elliptic.Planar
import StationaryHarmonic.Elliptic.Step1
import StationaryHarmonic.Elliptic.Step2
import StationaryHarmonic.Elliptic.Theorem15
import StationaryHarmonic.Elliptic.Higher
import StationaryHarmonic.Elliptic.Sharp

/-!
# Section 5: uniformly elliptic conductances

Namespace `StationaryHarmonic.Elliptic`. Section 5.1 (`\label{s.planar}`) proves Theorem 1.5(a) by
planarity (Lemma 5.1) and Hölder decay at the boundary (Lemma 5.2); Section 5.2 (`s.examples`)
constructs the counterexamples of Theorem 1.5(b); Section 5.3 (`s.higher`) proves Theorem 1.6.

| Paper | File |
| --- | --- |
| Definitions | `Elliptic/Defs.lean` |
| The random walk with conductances `a`, stopped on leaving a set (first-step analysis, minimum principle) | `Elliptic/Walk.lean` |
| Lemma 5.1 and Steps 1–2 of its proof | `Elliptic/Planar.lean` |
| The crossing estimate of Chelkak, Lemma 2.10, in the instance used | `Elliptic/Crossing.lean` |
| Lemma 5.2 | `Elliptic/Hitting.lean` |
| Theorem 1.5(a), Step 1 | `Elliptic/Step1.lean` |
| Theorem 1.5(a), Step 2 | `Elliptic/Step2.lean` |
| Theorem 1.5(a): `t_n → ∞`, the reduction by stationarity, the theorem | `Elliptic/Theorem15.lean` |
| Theorem 1.5(b), Steps 1–4 | `Elliptic/Sharp.lean`, `Elliptic/Sharp/Basic.lean`, `Elliptic/Sharp/Prob.lean`, `Elliptic/Sharp/Bounded.lean` |
| Section 5.3: Lemma 5.3, (5.1)–(5.4), Theorem 1.6 | `Elliptic/Higher.lean` |
-/
