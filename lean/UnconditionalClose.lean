import OAI.Hierarchy.Flat
import PentagramOperational
import PentagramOperationalRate
import TraceCurve
import Separate
import ClassEval
import Generic
import DiagonalLaw

namespace Paper4Closed
universe u

theorem closed_pentagram_exact_limit (k : Type u) [Field k] :
    Filter.Tendsto
      (fun q : ℕ => ExactRate.rate (PentagramOperational.evenTensor k q) (PentagramOperational.oddTensor k q))
      Filter.atTop (nhds ((2 + Real.sqrt 5) / 5)) :=
  PentagramOperational.pentagram_exact_limit (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_pentagram_two_sided_limit (k : Type u) [Field k] :
    Filter.Tendsto
      (fun q : ℕ => ExactRate.rate (PentagramOperationalRate.S_C5 k q) (PentagramOperationalRate.T_C5 k q))
      Filter.atTop (nhds ((2 + Real.sqrt 5) / 5)) ∧
    Filter.Tendsto
      (fun q : ℕ => ExactRate.rate (PentagramOperationalRate.T_C5 k q) (PentagramOperationalRate.S_C5 k q))
      Filter.atTop (nhds ((2 + Real.sqrt 5) / 5)) :=
  PentagramOperationalRate.pentagram_exact_limit (OAI.Hierarchy.HasSpectralFlat.plane k)

theorem closed_free_semiring_and_catalytic (k : Type u) [Field k] (q : ℕ) (hq : 2 ≤ q) :
    C5Spec.Dense k q ∧ C5Spec.Strict k q ∧ C5Spec.Free k q ∧ C5Spec.OnePoint k := by
  have hp := OAI.Hierarchy.HasSpectralFlat.plane k
  exact ⟨FiveProof.dense k q hp hq, FiveProof.strict k q hp hq, FiveProof.free k q hp hq, FiveProof.one k hp⟩

end Paper4Closed
#print axioms OAI.Hierarchy.HasSpectralFlat.plane
#print axioms Paper4Closed.closed_pentagram_exact_limit
#print axioms Paper4Closed.closed_pentagram_two_sided_limit
#print axioms Paper4Closed.closed_free_semiring_and_catalytic
