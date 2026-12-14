import OneGoal
import TraceCurve

noncomputable section
namespace FiveProof
open Real OAI.Computability.VPVNP.WireTensor RectangleSite Filter Topology
open OAI.LinearAlgebra.SpectralBooks SiteTensor
universe u

abbrev Test (C : Set ℝ) := {q : ℕ // 2 ≤ q} × (Σ A : Finset (ℕ × ℕ), A → C)
def coeff {C : Set ℝ} (p : Test C) (i : ℕ × ℕ) : ℝ :=
  if h : i ∈ p.2.1 then (p.2.2 ⟨i,h⟩).val else 0
def checkAt {C : Set ℝ} (p : Test C) (s : ℝ) : ℝ :=
  let q : ℝ := p.1.val
  ∑ i ∈ p.2.1, coeff p i * X q (s*(log q/21)) ^ i.1 * Y q (s*(log q/21)) ^ i.2
def good {C : Set ℝ} (p : Test C) := {s : ℝ | checkAt p s = 0 → ∀ i ∈ p.2.1, coeff p i = 0}

theorem generic_test {C : Set ℝ} (p : Test C) : IsOpen (good p) ∧ Dense (good p) := by
  by_cases h : ∀ i ∈ p.2.1, coeff p i = 0
  · have e : good p = Set.univ := Set.eq_univ_of_forall (fun _ _ => h)
    rw [e]; exact ⟨isOpen_univ,dense_univ⟩
  let q : ℝ := p.1.val
  let L := log q / 21
  have hq : 1 < q := by
    have := p.1.property
    dsimp only [q]; exact_mod_cast (show 1 < p.1.val by omega)
  have hl : 0 < L := div_pos (log_pos hq) (by norm_num)
  have ha (s : ℝ) : AnalyticAt ℝ (checkAt p) s :=
    (analytic_sum (analytic_X q) (analytic_Y q) p.2.1 (coeff p) (s*L)).comp (f := fun z : ℝ => z*L)
      (analyticAt_id.fun_mul (analyticAt_const (v := L)))
  have e : good p = {s | checkAt p s ≠ 0} := by
    ext x; exact ⟨fun h₁ hx => h (h₁ hx), fun hn hx => (hn hx).elim⟩
  rw [e]
  refine ⟨isOpen_ne_fun (continuous_iff_continuousAt.mpr fun s =>
    (ha s).continuousAt) continuous_const, dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨s,hs⟩
  by_contra hn
  have hz : checkAt p =ᶠ[𝓝 s] 0 := Filter.mem_of_superset (hu.mem_nhds hs)
    fun {x} hx => by
      change checkAt p x = 0
      by_contra hne
      exact hn ⟨x,hx,hne⟩
  have hh : AnalyticOnNhd ℝ (checkAt p) Set.univ := fun x _ => ha x
  have hall := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hz
  apply h
  apply no_relation (zero_lt_one.trans hq) hl p.2.1 (coeff p)
  intro x _ _
  have hx : checkAt p (x/L) = 0 := hall (Set.mem_univ _)
  simpa only [checkAt,show x / L * (log (p.1.val:ℝ)/21) = x from div_mul_cancel₀ _ hl.ne']
    using hx

theorem select_parameter (C : Set ℝ) (hc : C.Countable) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∀ p : Test C, s ∈ good p := by
  let : Countable C := hc.to_subtype
  have h : Dense (⋂ p : Test C, good p) := dense_iInter_of_isOpen
    (fun p => (generic_test p).1) (fun p => (generic_test p).2)
  obtain ⟨s,hs,hg⟩ := h.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  exact ⟨s,hs,Set.mem_iInter.mp hg⟩

theorem one (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    C5Spec.OnePoint k := by
  intro C hc
  obtain ⟨s,hs,hg⟩ := select_parameter C hc
  obtain ⟨P⟩ := hp
  obtain ⟨F,hF⟩ := normalized_distances P edge
  obtain ⟨G,hG⟩ := AnchorProof.interpolate F 0 (1-s) (sub_nonneg.mpr hs.2.le)
    (sub_le_self 1 hs.1.le)
  refine ⟨G,?_⟩
  intro q hq A c hC he
  let p : Test C := ⟨⟨q,hq⟩,⟨A,fun i => ⟨c i.val,hC i.val i.property⟩⟩⟩
  have heq (i : ℕ × ℕ) (hi : i ∈ A) : coeff p i = c i := by simp [coeff,p,hi]
  have hw := evaluate hq G (s*(log q/21)) (1-s) (by ring) (fun i j ne => by
    rw [hG i j ne,hF,width]; rfl)
  rw [hw.1,hw.2] at he
  have test : checkAt p s = 0 := by
    refine Eq.trans (Finset.sum_congr (s₁ := A) rfl ?_) he
    intro i hi
    rw [heq i hi]
  intro i hi
  exact (heq i hi).symm.trans (hg p test i hi)
end FiveProof
#print axioms FiveProof.generic_test
#print axioms FiveProof.select_parameter
#print axioms FiveProof.one
