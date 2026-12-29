import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.BindingReserves
import AuctionCompetition.Integration
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Duopoly Asking-Price Uniqueness, Continuity, and Pure-Equilibrium Impossibility

Formalizes:
1. The compact asking-price triangle `APParam` and mechanism constructor `apMech`, plus the
   exact continuous revenue formula `sellerRev_apMech`.
2. Compactness of effective distributions via Arzelà–Ascoli and Stieltjes/Radon–Nikodym
   visit-strategy extraction.
3. Unconditional existence of sequentially rational continuations (`exists_duopoly_ap_isSR`)
   for every duopoly asking-price pair `(p₁, p₂) : APParam × APParam`.
4. **Theorem S2.4 (`thm_duopoly_ap_unique`)**: Essential uniqueness (and strict uniqueness
   off shared flat pools) for every duopoly asking-price pair with `min p₁.r p₂.r < 1`,
   zero revenue at `min p₁.r p₂.r = 1`, the unique payoff function `apRev`, and
   **Joint Continuity (`apRev_continuous`)** (Steps 1–2 of Theorem R1.1).
5. **Theorem S4.1 (`thm_pure_ap_fail_uniform_m2n2`)**: Complete impossibility of symmetric
   pure asking-price equilibria `(apMech p, apMech p)` for every `p : APParam` on the uniform
   duopoly two-buyer market (`m = n = 2`, `F(v) = v`).
-/

open MeasureTheory Set Filter Topology
open scoped Classical

namespace AuctionCompetition

/-! ### Section 1: Asking-Price Triangle `APParam`, `apMech`, and Exact Revenue Identity -/

/-- The compact asking-price triangle `Δ = {(r, β) ∈ [0, 1]² : r ≤ β}`. -/
def APParam : Type := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

namespace APParam

instance : MetricSpace APParam := inferInstanceAs (MetricSpace {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1})

/-- Reserve price `r` of an asking-price mechanism. -/
def r (p : APParam) : ℝ := p.val.1

/-- Pool upper endpoint `β` of an asking-price mechanism (`r = β` is `SPA(r)`). -/
def β (p : APParam) : ℝ := p.val.2

lemma hr0 (p : APParam) : 0 ≤ p.r := p.property.1
lemma hrβ (p : APParam) : p.r ≤ p.β := p.property.2.1
lemma hβ1 (p : APParam) : p.β ≤ 1 := p.property.2.2
lemma hr1 (p : APParam) : p.r ≤ 1 := p.hrβ.trans p.hβ1
lemma hβ0 (p : APParam) : 0 ≤ p.β := p.hr0.trans p.hrβ

@[ext]
lemma ext {p q : APParam} (hr : p.r = q.r) (hβ : p.β = q.β) : p = q :=
  Subtype.ext (Prod.ext hr hβ)

lemma continuous_r : Continuous APParam.r := continuous_fst.comp continuous_subtype_val
lemma continuous_β : Continuous APParam.β := continuous_snd.comp continuous_subtype_val

/-- `APParam` is a compact metric space. -/
instance : CompactSpace APParam := by
  rw [← isCompact_univ_iff]
  have hsub : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ 1} := isClosed_le continuous_snd continuous_const
      exact h1.inter (h2.inter h3)
    · intro p hp
      exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  exact isCompact_iff_isCompact_univ.mp hsub

/-- Construct an `APParam` from `0 ≤ r ≤ β ≤ 1`. -/
def mk (r β : ℝ) (hr0 : 0 ≤ r) (hrβ : r ≤ β) (hβ1 : β ≤ 1) : APParam :=
  ⟨(r, β), hr0, hrβ, hβ1⟩

/-- Standard second-price auction `SPA(r)` viewed in `APParam`. -/
def spa (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : APParam :=
  ⟨(r, r), hr0, le_rfl, hr1⟩

end APParam

/-- Asking-price hierarchical mechanism: `SPA r` when `r = β`, and `(r, [(r, β)])` when `r < β`. -/
noncomputable def apMech (p : APParam) : HierarchicalMech :=
  if h : p.r < p.β then
    { r := p.r
      hr0 := p.hr0
      hr1 := p.hr1
      pools := [⟨p.r, p.β, h⟩]
      hpools_in := by
        intro I hI
        simp only [List.mem_singleton] at hI
        subst hI
        exact ⟨le_rfl, p.hβ1⟩
      hpools_disj := List.pairwise_singleton _ _ }
  else
    SPA p.r p.hr0 p.hr1

lemma apMech_r (p : APParam) : (apMech p).r = p.r := by
  unfold apMech; split_ifs <;> rfl

lemma apMech_eq_SPA {p : APParam} (h : p.r = p.β) :
    apMech p = SPA p.r p.hr0 p.hr1 := by
  unfold apMech
  rw [dite_eq_right_iff.mpr (by intro hlt; linarith)]

lemma apMech_eq_askingMech {p : APParam} (h : p.r < p.β) :
    apMech p = askingMech p.r p.β p.hr0 h p.hβ1 := by
  unfold apMech askingMech
  rw [dite_eq_left_of_eq_true (eq_true h)]

lemma alloc_apMech_lt_r (M : Market) (p : APParam) (G : ℝ → ℝ) {v : ℝ} (hv : v < p.r) :
    alloc M (apMech p) G v = 0 := by
  apply alloc_below_r; rwa [apMech_r]

lemma alloc_apMech_in_pool (M : Market) (p : APParam) (G : ℝ → ℝ) {v : ℝ}
    (hv1 : p.r < v) (hv2 : v < p.β) :
    alloc M (apMech p) G v = poolAvg M.n (G p.r) (G p.β) := by
  have h : p.r < p.β := hv1.trans hv2
  unfold apMech
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact alloc_in_pool M _ G (I := ⟨p.r, p.β, h⟩) (by simp) ⟨hv1, hv2⟩

lemma alloc_apMech_ge_β (M : Market) (p : APParam) (G : ℝ → ℝ) {v : ℝ} (hv : p.β ≤ v) :
    alloc M (apMech p) G v = (G v) ^ (M.n - 1) := by
  apply alloc_off_pools
  · rw [apMech_r]; exact p.hrβ.trans hv
  · intro I hI
    unfold apMech at hI
    split_ifs at hI with hlt
    · simp only [List.mem_singleton] at hI
      subst hI
      intro hmem; linarith [hmem.2]
    · simp [SPA] at hI

lemma alloc_apMech_at_r (M : Market) (p : APParam) (G : ℝ → ℝ) :
    alloc M (apMech p) G p.r = (G p.r) ^ (M.n - 1) := by
  apply alloc_off_pools
  · rw [apMech_r]
  · intro I hI
    unfold apMech at hI
    split_ifs at hI with hlt
    · simp only [List.mem_singleton] at hI
      subst hI
      intro hmem; linarith [hmem.1]
    · simp [SPA] at hI

/-- Duopoly asking-price profile `(apMech p₁, apMech p₂)` for `M.m = 2`. -/
noncomputable def duopolyAPProfile (M : Market) (_hm : M.m = 2) (p₁ p₂ : APParam) :
    Fin M.m → HierarchicalMech :=
  fun j => if j = 0 then apMech p₁ else apMech p₂

lemma fin_eq_zero_or_rivalIdx (M : Market) (hm : M.m = 2) (j : Fin M.m) :
    j = 0 ∨ j = rivalIdx M := by
  rcases j with ⟨k, hk⟩
  have hk2 : k < 2 := by omega
  interval_cases k
  · left; exact Fin.ext rfl
  · right; exact Fin.ext rfl

lemma duopoly_effDist_sum (M : Market) (hm : M.m = 2) (θ : VisitStrategy M) {v : ℝ} (hv : v ≤ 1) :
    effDist M θ 0 v + effDist M θ (rivalIdx M) v = 1 + M.F v := by
  have hsum := effDist_sum_one_sub θ hv
  have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_eq_zero_or_rivalIdx M hm j
  rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm] at hsum
  linarith

lemma duopoly_theta_sum (M : Market) (hm : M.m = 2) (θ : VisitStrategy M)
    {v : ℝ} (hv : v ∈ Icc M.a 1) :
    θ.θ 0 v + θ.θ (rivalIdx M) v = 1 := by
  have hsum := θ.hsum v hv
  have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_eq_zero_or_rivalIdx M hm j
  rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm] at hsum
  exact hsum

/-- Swap seller 0 and seller 1 in a duopoly visit strategy. -/
noncomputable def swapVisit (M : Market) (_hm : M.m = 2) (θ : VisitStrategy M) : VisitStrategy M where
  θ j v := if j = 0 then θ.θ (rivalIdx M) v else θ.θ 0 v
  hmeas j := by split_ifs <;> exact θ.hmeas _
  hnonneg j v := by split_ifs <;> exact θ.hnonneg _ _
  hsum v hv := by
    have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin_eq_zero_or_rivalIdx M _hm j
    rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm]
    simp only [ite_true, ite_eq_right_iff.mpr (fun h => absurd h (rivalIdx_ne_zero M))]
    linarith [duopoly_theta_sum M _hm θ hv]

lemma effDist_swapVisit_zero (M : Market) (hm : M.m = 2) (θ : VisitStrategy M) (v : ℝ) :
    effDist M (swapVisit M hm θ) 0 v = effDist M θ (rivalIdx M) v := by
  simp [effDist, swapVisit]

lemma effDist_swapVisit_rival (M : Market) (hm : M.m = 2) (θ : VisitStrategy M) (v : ℝ) :
    effDist M (swapVisit M hm θ) (rivalIdx M) v = effDist M θ 0 v := by
  simp [effDist, swapVisit, rivalIdx_ne_zero M]

lemma isSR_swapVisit (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) {θ : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    IsSR M (duopolyAPProfile M hm p₂ p₁) (swapVisit M hm θ) := by
  have h0 : effDist M (swapVisit M hm θ) 0 = effDist M θ (rivalIdx M) :=
    funext (effDist_swapVisit_zero M hm θ)
  have h1 : effDist M (swapVisit M hm θ) (rivalIdx M) = effDist M θ 0 :=
    funext (effDist_swapVisit_rival M hm θ)
  filter_upwards [hSR] with v hv j k hjpos
  rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl <;>
  rcases fin_eq_zero_or_rivalIdx M hm k with rfl | rfl
  · exact le_rfl
  · have hpos' : 0 < θ.θ (rivalIdx M) v := by simpa [swapVisit] using hjpos
    have h := hv (rivalIdx M) 0 hpos'
    simp only [duopolyAPProfile, ite_true,
      ite_eq_right_iff.mpr (fun h => absurd h (rivalIdx_ne_zero M))] at h ⊢
    rwa [h0, h1]
  · have hpos' : 0 < θ.θ 0 v := by simpa [swapVisit, rivalIdx_ne_zero M] using hjpos
    have h := hv 0 (rivalIdx M) hpos'
    simp only [duopolyAPProfile, ite_true,
      ite_eq_right_iff.mpr (fun h => absurd h (rivalIdx_ne_zero M))] at h ⊢
    rwa [h0, h1]
  · exact le_rfl

/-- Surplus formula for an asking-price mechanism `apMech p` inside `[p.r, p.β]`. -/
lemma surplus_apMech_in_pool (M : Market) (p : APParam) (G : ℝ → ℝ)
    (hmono : MonotoneOn G (Iic 1)) (hnn : ∀ v ≤ 1, 0 ≤ G v)
    {v : ℝ} (hv1 : p.r ≤ v) (hv2 : v ≤ p.β) :
    surplus M (apMech p) G v = (v - p.r) * poolAvg M.n (G p.r) (G p.β) := by
  have h0 : surplus M (apMech p) G p.r = 0 :=
    surplus_zero_of_le_r M (apMech p) G p.hr0 (by rw [apMech_r])
  have hsub := surplus_sub M (apMech p) G hmono hnn p.hr1 (hv2.trans p.hβ1)
  rw [h0, sub_zero] at hsub
  rw [hsub]
  have hcongr : ∫ t in p.r..v, alloc M (apMech p) G t =
      ∫ _ in p.r..v, poolAvg M.n (G p.r) (G p.β) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂volume, t ≠ v := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t htv hmem
    rw [uIoc_of_le hv1] at hmem
    exact alloc_apMech_in_pool M p G hmem.1 (lt_of_lt_of_le (lt_of_le_of_ne hmem.2 htv) hv2)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- Surplus formula for an asking-price mechanism `apMech p` on `[p.β, 1]`. -/
lemma surplus_apMech_ge_β (M : Market) (p : APParam) (G : ℝ → ℝ)
    (hmono : MonotoneOn G (Iic 1)) (hnn : ∀ v ≤ 1, 0 ≤ G v)
    {v : ℝ} (hv1 : p.β ≤ v) (hv2 : v ≤ 1) :
    surplus M (apMech p) G v =
      (p.β - p.r) * poolAvg M.n (G p.r) (G p.β) + ∫ u in p.β..v, (G u) ^ (M.n - 1) := by
  have hβ := surplus_apMech_in_pool M p G hmono hnn p.hrβ le_rfl
  have hsub := surplus_sub M (apMech p) G hmono hnn p.hβ1 hv2
  rw [hβ] at hsub
  have hcongr : ∫ u in p.β..v, alloc M (apMech p) G u = ∫ u in p.β..v, (G u) ^ (M.n - 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv1] at hu
    exact alloc_apMech_ge_β M p G hu.1
  linarith

/-- Power integral identity for `G = effDist M θ j`:
`k * ∫_x^1 G(u)^(k-1) * θ_j(u) * f(u) du = 1 - G(x)^k` for every `k ≥ 1` and `x ≤ 1`. -/
lemma effDist_pow_integral (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ x : ℝ, x ≤ 1 →
      (k : ℝ) * ∫ u in x..1, (effDist M θ j u) ^ (k - 1) * (θ.θ j u * M.f u) =
        1 - (effDist M θ j x) ^ k := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun t => θ.θ j t * M.f t
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx
    cases k with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one]
      have h := effDist_sub θ j hx le_rfl
      rw [vs_effDist_one] at h
      linarith
    | succ m =>
      have hG_cont : ContinuousOn G (Icc x 1) := (effDist_continuousOn θ j).mono Icc_subset_Iic_self
      have hw_int : IntegrableOn w (Ioc x 1) volume := (θ.mul_f_intervalIntegrable j hx le_rfl).1
      have hG_m_ivl : IntervalIntegrable (fun u => (G u) ^ m * w u) volume x 1 := by
        have hcont : ContinuousOn (fun u => (G u) ^ m) (uIcc x 1) := by
          rw [uIcc_of_le hx]; exact hG_cont.pow m
        exact ((θ.mul_f_intervalIntegrable j hx le_rfl).continuousOn_mul hcont).congr_ae
          (Filter.Eventually.of_forall fun u => by ring)
      have hG_m1_ivl : IntervalIntegrable (fun u => (G u) ^ (m + 1) * w u) volume x 1 := by
        have hcont : ContinuousOn (fun u => (G u) ^ (m + 1)) (uIcc x 1) := by
          rw [uIcc_of_le hx]; exact hG_cont.pow (m + 1)
        exact ((θ.mul_f_intervalIntegrable j hx le_rfl).continuousOn_mul hcont).congr_ae
          (Filter.Eventually.of_forall fun u => by ring)
      have hprod_int : Integrable (fun p : ℝ × ℝ => ((G p.1) ^ m * w p.1) * w p.2)
          ((volume.restrict (Ioc x 1)).prod (volume.restrict (Ioc x 1))) :=
        hG_m_ivl.1.mul_prod hw_int
      have hF_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      have hF_int : Integrable (Function.uncurry fun u t => if t ≤ u then ((G u) ^ m * w u) * w t else 0)
          ((volume.restrict (Ioc x 1)).prod (volume.restrict (Ioc x 1))) := by
        have heq : (Function.uncurry fun u t => if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => ((G p.1) ^ m * w p.1) * w p.2) := by
          ext p; simp [Function.uncurry, Set.indicator]
        rw [heq]; exact hprod_int.indicator hF_meas
      have hswap := MeasureTheory.integral_integral_swap hF_int
      have hL : ∫ u in Ioc x 1, (∫ t in Ioc x 1, if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
          (∫ u in x..1, (G u) ^ (m + 1) * w u) - G x * ∫ u in x..1, (G u) ^ m * w u := by
        have hinner : ∀ u ∈ Ioc x 1,
            (∫ t in Ioc x 1, if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
              ((G u) ^ m * w u) * (G u - G x) := by
          intro u hu
          have hpull : (fun t => if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
              (fun t => ((G u) ^ m * w u) * (if t ≤ u then w t else 0)) := by
            ext t; split_ifs <;> ring
          rw [hpull, MeasureTheory.integral_const_mul]
          congr 1
          have hset : (∫ t in Ioc x 1, if t ≤ u then w t else 0) =
              ∫ t in Ioc x 1 ∩ Iic u, w t := by
            rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => by simp [Set.indicator])
          rw [hset]
          have hinter : Ioc x 1 ∩ Iic u = Ioc x u := by
            ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu.2⟩, h2⟩⟩
          rw [hinter, ← intervalIntegral.integral_of_le hu.1.le]
          exact (effDist_sub θ j hx hu.2).symm
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner]
        have hrw : (fun u => ((G u) ^ m * w u) * (G u - G x)) =
            (fun u => (G u) ^ (m + 1) * w u - G x * ((G u) ^ m * w u)) := by
          ext u; rw [pow_succ]; ring
        rw [← intervalIntegral.integral_of_le hx, hrw,
            intervalIntegral.integral_sub hG_m1_ivl (hG_m_ivl.const_mul (G x)),
            intervalIntegral.integral_const_mul]
      have ihm := ih (by omega : 1 ≤ m + 1)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hR : ∫ t in Ioc x 1, (∫ u in Ioc x 1, if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
          ((1 - G x) - ∫ t in x..1, (G t) ^ (m + 1) * w t) / ((m + 1 : ℕ) : ℝ) := by
        have hinner : ∀ t ∈ Ioc x 1,
            (∫ u in Ioc x 1, if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
              ((1 - (G t) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) * w t := by
          intro t ht
          have hpull : (fun u => if t ≤ u then ((G u) ^ m * w u) * w t else 0) =
              (fun u => (if t ≤ u then (G u) ^ m * w u else 0) * w t) := by
            ext u; split_ifs <;> ring
          rw [hpull, MeasureTheory.integral_mul_const]
          congr 1
          have hset : (∫ u in Ioc x 1, if t ≤ u then (G u) ^ m * w u else 0) =
              ∫ u in Ioc x 1 ∩ Ici t, (G u) ^ m * w u := by
            rw [← MeasureTheory.setIntegral_indicator measurableSet_Ici]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => by simp [Set.indicator])
          rw [hset]
          have hinter : Ioc x 1 ∩ Ici t = Icc t 1 := by
            ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le ht.1 h1, h2⟩, h1⟩⟩
          rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
          have hi := ihm t ht.2
          simp only [Nat.add_sub_cancel] at hi
          exact eq_div_of_mul_eq hm1_ne (by rw [mul_comm]; exact hi)
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
            ← intervalIntegral.integral_of_le hx]
        have hrw : (fun t => ((1 - (G t) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) * w t) =
            (fun t => (1 / ((m + 1 : ℕ) : ℝ)) * (w t - (G t) ^ (m + 1) * w t)) := by
          ext t; ring
        rw [hrw, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub (θ.mul_f_intervalIntegrable j hx le_rfl) hG_m1_ivl]
        have hsub := effDist_sub θ j hx le_rfl
        rw [vs_effDist_one] at hsub
        have hw_eq : ∫ t in x..1, w t = 1 - G x := by linarith
        rw [hw_eq]; ring
      have hix := ihm x hx
      simp only [Nat.add_sub_cancel] at hix
      have hG_m_eq : ∫ u in x..1, (G u) ^ m * w u = (1 - (G x) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) :=
        eq_div_of_mul_eq hm1_ne (by rw [mul_comm]; exact hix)
      have heq : (∫ u in x..1, (G u) ^ (m + 1) * w u) - G x * ((1 - (G x) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) =
          ((1 - G x) - ∫ t in x..1, (G t) ^ (m + 1) * w t) / ((m + 1 : ℕ) : ℝ) := by
        rw [← hG_m_eq, ← hL, ← hR]; exact hswap
      have hmul := congr_arg (fun z => ((m + 1 : ℕ) : ℝ) * z) heq
      field_simp [hm1_ne] at hmul
      change ((m + 1 + 1 : ℕ) : ℝ) * ∫ u in x..1, (G u) ^ (m + 1) * w u = 1 - (G x) ^ (m + 2)
      push_cast at hmul ⊢
      rw [pow_succ]
      linarith

/-- Integration by parts for `G = effDist M θ j` on `[b, 1]` (`b ≤ 1`):
`n * ∫_b^1 v * G(v)^(n-1) * θ_j(v) * f(v) dv = 1 - b * G(b)^n - ∫_b^1 G(v)^n dv`. -/
lemma effDist_ibp_top (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {b : ℝ} (hb1 : b ≤ 1) :
    let G := effDist M θ j
    (M.n : ℝ) * ∫ v in b..1, v * (G v) ^ (M.n - 1) * (θ.θ j v * M.f v) =
      1 - b * (G b) ^ M.n - ∫ v in b..1, (G v) ^ M.n := by
  intro G
  let w : ℝ → ℝ := fun t => θ.θ j t * M.f t
  let g : ℝ → ℝ := fun v => (M.n : ℝ) * ((G v) ^ (M.n - 1) * w v)
  have hG_cont : ContinuousOn G (Icc b 1) := (effDist_continuousOn θ j).mono Icc_subset_Iic_self
  have hg_ivl : IntervalIntegrable g volume b 1 := by
    have hcont : ContinuousOn (fun v => (G v) ^ (M.n - 1)) (uIcc b 1) := by
      rw [uIcc_of_le hb1]; exact hG_cont.pow (M.n - 1)
    exact (((θ.mul_f_intervalIntegrable j hb1 le_rfl).continuousOn_mul hcont).congr_ae
      (Filter.Eventually.of_forall fun u => by ring)).const_mul (M.n : ℝ)
  have hprod_int : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * g p.2)
      ((volume.restrict (Ioc b 1)).prod (volume.restrict (Ioc b 1))) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hg_ivl.1
  have hF_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hF_int : Integrable (Function.uncurry fun u v => if u ≤ v then g v else 0)
      ((volume.restrict (Ioc b 1)).prod (volume.restrict (Ioc b 1))) := by
    have heq : (Function.uncurry fun u v => if u ≤ v then g v else 0) =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p => (1 : ℝ) * g p.2) := by
      ext p; simp [Function.uncurry, Set.indicator]
    rw [heq]; exact hprod_int.indicator hF_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hL : ∫ u in Ioc b 1, (∫ v in Ioc b 1, if u ≤ v then g v else 0) =
      (1 - b) - ∫ u in b..1, (G u) ^ M.n := by
    have hinner : ∀ u ∈ Ioc b 1, (∫ v in Ioc b 1, if u ≤ v then g v else 0) = 1 - (G u) ^ M.n := by
      intro u hu
      have hset : (∫ v in Ioc b 1, if u ≤ v then g v else 0) = ∫ v in Ioc b 1 ∩ Ici u, g v := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Ici]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => by simp [Set.indicator])
      rw [hset]
      have hinter : Ioc b 1 ∩ Ici u = Icc u 1 := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, h1⟩⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul]
      exact effDist_pow_integral M θ j M.n (by have := M.hn; omega) u hu.2
    have hGn_ivl : IntervalIntegrable (fun u => (G u) ^ M.n) volume b 1 :=
      (hG_cont.pow M.n).intervalIntegrable_of_Icc hb1
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        ← intervalIntegral.integral_of_le hb1,
        intervalIntegral.integral_sub intervalIntegrable_const hGn_ivl,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hR : ∫ v in Ioc b 1, (∫ u in Ioc b 1, if u ≤ v then g v else 0) =
      (∫ v in b..1, v * g v) - b * (1 - (G b) ^ M.n) := by
    have hinner : ∀ v ∈ Ioc b 1, (∫ u in Ioc b 1, if u ≤ v then g v else 0) = (v - b) * g v := by
      intro v hv
      have hpull : (fun u => if u ≤ v then g v else 0) = (fun u => (if u ≤ v then (1 : ℝ) else 0) * g v) := by
        ext u; split_ifs <;> ring
      rw [hpull, MeasureTheory.integral_mul_const]
      congr 1
      have hset : (∫ u in Ioc b 1, if u ≤ v then (1 : ℝ) else 0) = ∫ _ in Ioc b 1 ∩ Iic v, (1 : ℝ) := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => by simp [Set.indicator])
      rw [hset]
      have hinter : Ioc b 1 ∩ Iic v = Ioc b v := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hv.2⟩, h2⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le hv.1.le, intervalIntegral.integral_const,
          smul_eq_mul, mul_one]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        ← intervalIntegral.integral_of_le hb1]
    have hrw : (fun v => (v - b) * g v) = (fun v => v * g v - b * g v) := by ext v; ring
    have hvg : IntervalIntegrable (fun v => v * g v) volume b 1 :=
      (hg_ivl.continuousOn_mul continuousOn_id).congr_ae (Filter.Eventually.of_forall fun v => by simp only [id_eq])
    rw [hrw, intervalIntegral.integral_sub hvg (hg_ivl.const_mul b),
        intervalIntegral.integral_const_mul]
    have hgb : ∫ v in b..1, g v = 1 - (G b) ^ M.n := by
      dsimp only [g]; rw [intervalIntegral.integral_const_mul]
      exact effDist_pow_integral M θ j M.n (by have := M.hn; omega) b hb1
    rw [hgb]
  have h1 : (M.n : ℝ) * ∫ v in b..1, v * (G v) ^ (M.n - 1) * w v = ∫ v in b..1, v * g v := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext v; dsimp only [g]; ring
  rw [h1]
  linarith [hswap, hL, hR]

/-- Continuous revenue functional `apRevFormula M p G` expressing `sellerRev M (apMech p) θ j`
purely in terms of `p : APParam` and `G = effDist M θ j`. -/
noncomputable def apRevFormula (M : Market) (p : APParam) (G : ℝ → ℝ) : ℝ :=
  let xbar := poolAvg M.n (G p.r) (G p.β)
  (M.n : ℝ) * p.r * xbar * (G p.β - G p.r)
  - (M.n : ℝ) * (p.β - p.r) * xbar * (1 - G p.β)
  + 1 - p.β * (G p.β) ^ M.n
  - ∫ v in p.β..1, ((M.n : ℝ) * (G v) ^ (M.n - 1) - ((M.n : ℝ) - 1) * (G v) ^ M.n)

/-- **Exact Asking-Price Revenue Identity**: For EVERY `M : Market`, `p : APParam`,
`θ : VisitStrategy M`, and `j : Fin M.m`,
`sellerRev M (apMech p) θ j = apRevFormula M p (effDist M θ j)`.
Notice this depends ONLY on `G = effDist M θ j` at `p.r`, at `p.β`, and on `[p.β, 1]`,
and is jointly continuous in `(p, G) ∈ APParam × C([0, 1], ℝ)`. -/
theorem sellerRev_apMech (M : Market) (p : APParam) (θ : VisitStrategy M) (j : Fin M.m) :
    sellerRev M (apMech p) θ j = apRevFormula M p (effDist M θ j) := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  let xbar := poolAvg M.n (G p.r) (G p.β)
  have hG_mono : MonotoneOn G (Iic 1) := vs_effDist_monotoneOn θ j
  have hG_nn : ∀ v ≤ 1, 0 ≤ G v := fun v hv => effDist_nonneg θ j hv
  have hG_le1 : ∀ v ≤ 1, G v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have hG_cont : ContinuousOn G (Iic 1) := effDist_continuousOn θ j
  -- Extend integral from `M.a..1` to `0..1` since `M.f = 0` on `[0, M.a)`
  have hrev_01 : sellerRev M (apMech p) θ j =
      (M.n : ℝ) * ∫ v in (0 : ℝ)..1, payment M (apMech p) G v * w v := by
    unfold sellerRev
    congr 1
    change ∫ v in M.a..1, payment M (apMech p) G v * θ.θ j v * M.f v = _
    have hmul : ∀ v, payment M (apMech p) G v * θ.θ j v * M.f v =
        payment M (apMech p) G v * w v := fun v => by dsimp only [w]; ring
    simp_rw [hmul]
    have hpay_ivl : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
        IntervalIntegrable (fun v => payment M (apMech p) G v * w v) volume c d := by
      intro c d hc0 hcd hd1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
      have hw_on : IntegrableOn w (Ioc c d) volume := (θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).1
      have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc c d)) :=
        (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn (hcd.trans hd1) hd1).1.aestronglyMeasurable
      have hsm : AEStronglyMeasurable (surplus M (apMech p) G) (volume.restrict (Ioc c d)) :=
        ((surplus_continuousOn M (apMech p) G hG_mono hG_nn hG_le1).mono
          (fun v (hv : v ∈ Ioc c d) => hv.2.trans hd1)).aestronglyMeasurable measurableSet_Ioc
      have hpm : AEStronglyMeasurable (payment M (apMech p) G) (volume.restrict (Ioc c d)) :=
        ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).sub hsm
      refine (hw_on.const_mul 2).mono' (hpm.mul hw_on.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun v hv => ?_
      have hv0 : 0 ≤ v := hc0.trans hv.1.le
      have hv1 : v ≤ 1 := hv.2.trans hd1
      have hx_nn := alloc_nonneg M (apMech p) G hG_nn hv1
      have hx_le := alloc_le_one M (apMech p) G hG_nn hG_le1 hv1
      have hs_nn : 0 ≤ surplus M (apMech p) G v :=
        intervalIntegral.integral_nonneg hv0 fun u hu => alloc_nonneg M (apMech p) G hG_nn (hu.2.trans hv1)
      have hs_le : surplus M (apMech p) G v ≤ 1 := by
        calc ∫ u in (0 : ℝ)..v, alloc M (apMech p) G u
            ≤ ∫ _ in (0 : ℝ)..v, (1 : ℝ) := intervalIntegral.integral_mono_on hv0
              (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn zero_le_one hv1)
              intervalIntegrable_const (fun u hu => alloc_le_one M (apMech p) G hG_nn hG_le1 (hu.2.trans hv1))
          _ = v := by simp
          _ ≤ 1 := hv1
      have hw_nn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv1)
      have hpay_abs : |payment M (apMech p) G v| ≤ 2 := by
        unfold payment; rw [abs_le]; constructor <;> nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]; nlinarith
    have hzero : ∫ v in (0 : ℝ)..M.a, payment M (apMech p) G v * w v = 0 := by
      have hcongr : ∫ v in (0 : ℝ)..M.a, payment M (apMech p) G v * w v = ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ v ∂volume, v ≠ M.a := by rw [ae_iff]; simp
        filter_upwards [hne] with v hva hmem
        rw [uIoc_of_le M.ha0] at hmem
        change payment M (apMech p) G v * (θ.θ j v * M.f v) = 0
        rw [M.hf_below v (lt_of_le_of_ne hmem.2 hva), mul_zero, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hpay_ivl 0 M.a le_rfl M.ha0 M.ha1.le) (hpay_ivl M.a 1 M.ha0 M.ha1.le le_rfl)
    linarith
  rw [hrev_01]
  -- Split `[0, 1]` into `[0, p.r]`, `[p.r, p.β]`, `[p.β, 1]`
  have hpay_ivl : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => payment M (apMech p) G v * w v) volume c d := by
    intro c d hc0 hcd hd1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hw_on : IntegrableOn w (Ioc c d) volume := (θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).1
    have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc c d)) :=
      (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn (hcd.trans hd1) hd1).1.aestronglyMeasurable
    have hsm : AEStronglyMeasurable (surplus M (apMech p) G) (volume.restrict (Ioc c d)) :=
      ((surplus_continuousOn M (apMech p) G hG_mono hG_nn hG_le1).mono
        (fun v (hv : v ∈ Ioc c d) => hv.2.trans hd1)).aestronglyMeasurable measurableSet_Ioc
    have hpm : AEStronglyMeasurable (payment M (apMech p) G) (volume.restrict (Ioc c d)) :=
      ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).sub hsm
    refine (hw_on.const_mul 2).mono' (hpm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv0 : 0 ≤ v := hc0.trans hv.1.le
    have hv1 : v ≤ 1 := hv.2.trans hd1
    have hx_nn := alloc_nonneg M (apMech p) G hG_nn hv1
    have hx_le := alloc_le_one M (apMech p) G hG_nn hG_le1 hv1
    have hs_nn : 0 ≤ surplus M (apMech p) G v :=
      intervalIntegral.integral_nonneg hv0 fun u hu => alloc_nonneg M (apMech p) G hG_nn (hu.2.trans hv1)
    have hs_le : surplus M (apMech p) G v ≤ 1 := by
      calc ∫ u in (0 : ℝ)..v, alloc M (apMech p) G u
          ≤ ∫ _ in (0 : ℝ)..v, (1 : ℝ) := intervalIntegral.integral_mono_on hv0
            (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn zero_le_one hv1)
            intervalIntegrable_const (fun u hu => alloc_le_one M (apMech p) G hG_nn hG_le1 (hu.2.trans hv1))
        _ = v := by simp
        _ ≤ 1 := hv1
    have hw_nn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv1)
    have hpay_abs : |payment M (apMech p) G v| ≤ 2 := by
      unfold payment; rw [abs_le]; constructor <;> nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]; nlinarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hpay_ivl 0 p.r le_rfl p.hr0 p.hr1) (hpay_ivl p.r 1 p.hr0 p.hr1 le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hpay_ivl p.r p.β p.hr0 p.hrβ p.hβ1) (hpay_ivl p.β 1 p.hβ0 p.hβ1 le_rfl)
  -- Piece 1: `[0, p.r]` vanishes
  have hP1 : ∫ v in (0 : ℝ)..p.r, payment M (apMech p) G v * w v = 0 := by
    have hcongr : ∫ v in (0 : ℝ)..p.r, payment M (apMech p) G v * w v = ∫ _ in (0 : ℝ)..p.r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ v ∂volume, v ≠ p.r := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with v hvr hmem
      rw [uIoc_of_le p.hr0] at hmem
      have hvlt : v < p.r := lt_of_le_of_ne hmem.2 hvr
      unfold payment
      rw [alloc_apMech_lt_r M p G hvlt, surplus_zero_of_le_r M (apMech p) G hmem.1.le (by rw [apMech_r]; exact hvlt.le)]
      ring
    rw [hcongr]; simp
  -- Piece 2: `[p.r, p.β]` equals `p.r * xbar * (G p.β - G p.r)`
  have hP2 : ∫ v in p.r..p.β, payment M (apMech p) G v * w v = p.r * xbar * (G p.β - G p.r) := by
    have hcongr : ∫ v in p.r..p.β, payment M (apMech p) G v * w v =
        ∫ v in p.r..p.β, (p.r * xbar) * w v := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ v ∂volume, v ≠ p.β := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with v hvβ hmem
      rw [uIoc_of_le p.hrβ] at hmem
      have hvlt : v < p.β := lt_of_le_of_ne hmem.2 hvβ
      unfold payment
      rw [alloc_apMech_in_pool M p G hmem.1 hvlt,
          surplus_apMech_in_pool M p G hG_mono hG_nn hmem.1.le hvlt.le]
      dsimp only [xbar]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, ← effDist_sub θ j p.hr1 p.hβ1]
  -- Piece 3: `[p.β, 1]`
  have hP3 : (M.n : ℝ) * ∫ v in p.β..1, payment M (apMech p) G v * w v =
      -(M.n : ℝ) * (p.β - p.r) * xbar * (1 - G p.β) + 1 - p.β * (G p.β) ^ M.n
      - ∫ v in p.β..1, ((M.n : ℝ) * (G v) ^ (M.n - 1) - ((M.n : ℝ) - 1) * (G v) ^ M.n) := by
    have hcongr : ∫ v in p.β..1, payment M (apMech p) G v * w v =
        ∫ v in p.β..1, (v * (G v) ^ (M.n - 1) * w v -
          ((p.β - p.r) * xbar) * w v - (∫ u in p.β..v, (G u) ^ (M.n - 1)) * w v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le p.hβ1] at hv
      dsimp only; unfold payment
      rw [alloc_apMech_ge_β M p G hv.1, surplus_apMech_ge_β M p G hG_mono hG_nn hv.1 hv.2]
      dsimp only [xbar]; ring
    have hG_β1_cont : ContinuousOn G (Icc p.β 1) := hG_cont.mono Icc_subset_Iic_self
    have hi1 : IntervalIntegrable (fun v => v * (G v) ^ (M.n - 1) * w v) volume p.β 1 := by
      have hcont : ContinuousOn (fun v => v * (G v) ^ (M.n - 1)) (uIcc p.β 1) := by
        rw [uIcc_of_le p.hβ1]; exact continuousOn_id.mul (hG_β1_cont.pow (M.n - 1))
      exact ((θ.mul_f_intervalIntegrable j p.hβ1 le_rfl).continuousOn_mul hcont).congr_ae
        (Filter.Eventually.of_forall fun v => by ring)
    have hi2 : IntervalIntegrable (fun v => ((p.β - p.r) * xbar) * w v) volume p.β 1 :=
      (θ.mul_f_intervalIntegrable j p.hβ1 le_rfl).const_mul _
    have hi3 : IntervalIntegrable (fun v => (∫ u in p.β..v, (G u) ^ (M.n - 1)) * w v) volume p.β 1 := by
      have hprim : ContinuousOn (fun v => ∫ u in p.β..v, (G u) ^ (M.n - 1)) (uIcc p.β 1) := by
        apply intervalIntegral.continuousOn_primitive_interval
        rw [uIcc_of_le p.hβ1]
        exact (hG_β1_cont.pow (M.n - 1)).integrableOn_Icc
      exact ((θ.mul_f_intervalIntegrable j p.hβ1 le_rfl).continuousOn_mul hprim).congr_ae
        (Filter.Eventually.of_forall fun v => by ring)
    rw [hcongr, intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
    -- Compute the three integrals
    have hI1 := effDist_ibp_top M θ j p.hβ1
    have hI2 : ∫ v in p.β..1, ((p.β - p.r) * xbar) * w v = (p.β - p.r) * xbar * (1 - G p.β) := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := effDist_sub θ j p.hβ1 le_rfl
      rw [vs_effDist_one] at hsub
      have hw_eq : ∫ v in p.β..1, w v = 1 - G p.β := by linarith
      rw [hw_eq]
    -- Fubini on `I3 = ∫_β^1 (∫_β^v G(u)^(n-1) du) * w(v) dv = ∫_β^1 (1 - G(u)) * G(u)^(n-1) du`
    have hI3 : ∫ v in p.β..1, (∫ u in p.β..v, (G u) ^ (M.n - 1)) * w v =
        ∫ u in p.β..1, (1 - G u) * (G u) ^ (M.n - 1) := by
      have hGpow_int : IntegrableOn (fun u => (G u) ^ (M.n - 1)) (Ioc p.β 1) volume :=
        ((hG_β1_cont.pow (M.n - 1)).intervalIntegrable_of_Icc p.hβ1).1
      have hw_int : IntegrableOn w (Ioc p.β 1) volume := (θ.mul_f_intervalIntegrable j p.hβ1 le_rfl).1
      have hprod : Integrable (fun q : ℝ × ℝ => (G q.1) ^ (M.n - 1) * w q.2)
          ((volume.restrict (Ioc p.β 1)).prod (volume.restrict (Ioc p.β 1))) :=
        hGpow_int.mul_prod hw_int
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
        isClosed_le continuous_fst continuous_snd |>.measurableSet
      have hF : Integrable (Function.uncurry fun u v => if u ≤ v then (G u) ^ (M.n - 1) * w v else 0)
          ((volume.restrict (Ioc p.β 1)).prod (volume.restrict (Ioc p.β 1))) := by
        have heq : (Function.uncurry fun u v => if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
            Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (fun q => (G q.1) ^ (M.n - 1) * w q.2) := by
          ext q; simp [Function.uncurry, Set.indicator]
        rw [heq]; exact hprod.indicator hmeas
      have hswap := MeasureTheory.integral_integral_swap hF
      have hL : ∫ u in Ioc p.β 1, (∫ v in Ioc p.β 1, if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
          ∫ u in p.β..1, (1 - G u) * (G u) ^ (M.n - 1) := by
        have hinner : ∀ u ∈ Ioc p.β 1,
            (∫ v in Ioc p.β 1, if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
              (1 - G u) * (G u) ^ (M.n - 1) := by
          intro u hu
          have hpull : (fun v => if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
              (fun v => (G u) ^ (M.n - 1) * (if u ≤ v then w v else 0)) := by
            ext v; split_ifs <;> ring
          rw [hpull, MeasureTheory.integral_const_mul]
          have hset : (∫ v in Ioc p.β 1, if u ≤ v then w v else 0) =
              ∫ v in Ioc p.β 1 ∩ Ici u, w v := by
            rw [← MeasureTheory.setIntegral_indicator measurableSet_Ici]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => by simp [Set.indicator])
          rw [hset]
          have hinter : Ioc p.β 1 ∩ Ici u = Icc u 1 := by
            ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, h1⟩⟩
          rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
          have hsub := effDist_sub θ j hu.2 le_rfl
          rw [vs_effDist_one] at hsub
          have hw_eq : ∫ v in u..1, w v = 1 - G u := by linarith
          rw [hw_eq, mul_comm]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
            ← intervalIntegral.integral_of_le p.hβ1]
      have hR : ∫ v in Ioc p.β 1, (∫ u in Ioc p.β 1, if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
          ∫ v in p.β..1, (∫ u in p.β..v, (G u) ^ (M.n - 1)) * w v := by
        have hinner : ∀ v ∈ Ioc p.β 1,
            (∫ u in Ioc p.β 1, if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
              (∫ u in p.β..v, (G u) ^ (M.n - 1)) * w v := by
          intro v hv
          have hpull : (fun u => if u ≤ v then (G u) ^ (M.n - 1) * w v else 0) =
              (fun u => (if u ≤ v then (G u) ^ (M.n - 1) else 0) * w v) := by
            ext u; split_ifs <;> ring
          rw [hpull, MeasureTheory.integral_mul_const]
          congr 1
          have hset : (∫ u in Ioc p.β 1, if u ≤ v then (G u) ^ (M.n - 1) else 0) =
              ∫ u in Ioc p.β 1 ∩ Iic v, (G u) ^ (M.n - 1) := by
            rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => by simp [Set.indicator])
          rw [hset]
          have hinter : Ioc p.β 1 ∩ Iic v = Ioc p.β v := by
            ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hv.2⟩, h2⟩⟩
          rw [hinter, ← intervalIntegral.integral_of_le hv.1.le]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
            ← intervalIntegral.integral_of_le p.hβ1]
      rw [← hR, ← hL, hswap]
    have hcomb : (∫ v in p.β..1, (G v) ^ M.n) + (M.n : ℝ) * ∫ u in p.β..1, (1 - G u) * (G u) ^ (M.n - 1) =
        ∫ v in p.β..1, ((M.n : ℝ) * (G v) ^ (M.n - 1) - ((M.n : ℝ) - 1) * (G v) ^ M.n) := by
      have hia : IntervalIntegrable (fun v => (G v) ^ M.n) volume p.β 1 :=
        (hG_β1_cont.pow M.n).intervalIntegrable_of_Icc p.hβ1
      have hib : IntervalIntegrable (fun v => (M.n : ℝ) * ((1 - G v) * (G v) ^ (M.n - 1))) volume p.β 1 :=
        (((continuousOn_const.sub hG_β1_cont).mul (hG_β1_cont.pow (M.n - 1))).intervalIntegrable_of_Icc p.hβ1).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hia hib]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      have hpow : G v * (G v) ^ (M.n - 1) = (G v) ^ M.n := by
        have hn1 : M.n = (M.n - 1) + 1 := by have := M.hn; omega
        conv_rhs => rw [hn1, pow_succ, mul_comm]
      nlinarith [show (G v) ^ M.n + (M.n : ℝ) * ((1 - G v) * (G v) ^ (M.n - 1)) =
        (M.n : ℝ) * (G v) ^ (M.n - 1) - ((M.n : ℝ) - 1) * (G v) ^ M.n +
        (M.n : ℝ) * ((G v) ^ M.n - G v * (G v) ^ (M.n - 1)) by ring]
    rw [mul_sub, mul_sub, hI1, hI2, hI3]
    linarith
  unfold apRevFormula
  dsimp only [G, xbar] at hsplit1 hsplit2 hP1 hP2 hP3 ⊢
  rw [← hsplit1, hP1, zero_add, ← hsplit2, mul_add, hP2, hP3]
  ring

/-! ### Section 2: Compact Space of Effective Distributions & Stieltjes/RN Extraction -/

/-- The unit interval `[0, 1]` as a compact subtype for `ContinuousMap`. -/
abbrev UnitI := Icc (0 : ℝ) 1

/-- The set of feasible duopoly seller-0 effective distributions on `[0, 1]`:
`G(1) = 1` and `0 ≤ G(y) - G(x) ≤ F(y) - F(x)` for all `0 ≤ x ≤ y ≤ 1`. -/
def EffDistSet (M : Market) : Set C(UnitI, ℝ) :=
  {G | G ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 ∧
       ∀ x y : UnitI, x ≤ y → 0 ≤ G y - G x ∧ G y - G x ≤ M.F y.1 - M.F x.1}

/-- Extend `G : C(UnitI, ℝ)` to `ℝ → ℝ` by clamping to `[0, 1]`. -/
def extendUnitI (G : C(UnitI, ℝ)) (v : ℝ) : ℝ :=
  G ⟨max 0 (min v 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma extendUnitI_eq {G : C(UnitI, ℝ)} {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    extendUnitI G v = G ⟨v, hv⟩ := by
  unfold extendUnitI
  congr 1; apply Subtype.ext
  change max 0 (min v 1) = v
  rw [min_eq_left hv.2, max_eq_right hv.1]

lemma extendUnitI_mem_Icc {M : Market} {G : C(UnitI, ℝ)} (hG : G ∈ EffDistSet M)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    extendUnitI G v ∈ Icc (M.F v) 1 := by
  rw [extendUnitI_eq hv]
  have h := hG.2 ⟨v, hv⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩ hv.2
  rw [hG.1, M.hF_1] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Construct an element of `EffDistSet M` from any `VisitStrategy M`. -/
noncomputable def effDistToC (M : Market) (θ : VisitStrategy M) (j : Fin M.m) : C(UnitI, ℝ) :=
  ⟨fun x => effDist M θ j x.1,
   continuousOn_iff_continuous_domRestrict.mp ((effDist_continuousOn θ j).mono Icc_subset_Iic_self)⟩

lemma effDistToC_mem (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    effDistToC M θ j ∈ EffDistSet M := by
  refine ⟨vs_effDist_one θ j, fun x y hxy => ?_⟩
  exact effDist_le_F_diff θ j hxy y.2.2

/-- **Arzelà–Ascoli Compactness**: `EffDistSet M` is compact in `C(UnitI, ℝ)` (uniform topology). -/
theorem isCompact_effDistSet (M : Market) : IsCompact (EffDistSet M) := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  have hF_lip : ∀ x y : UnitI, x ≤ y → M.F y.1 - M.F x.1 ≤ B * (y.1 - x.1) := by
    intro x y hxy
    rw [← M.integral_f x.2.2 y.2.2]
    calc ∫ t in x.1..y.1, M.f t
        ≤ ∫ _ in x.1..y.1, B := intervalIntegral.integral_mono_on hxy
          (M.f_intervalIntegrable x.2.2 y.2.2) intervalIntegrable_const
          (fun t ht => hB t (ht.2.trans y.2.2))
      _ = B * (y.1 - x.1) := by simp [mul_comm]
  -- 1. Pointwise image is closed in the compact product `UnitI → Icc 0 1`
  have hpt_compact : IsCompact (ContinuousMap.toFun '' EffDistSet M) := by
    have hprod : IsCompact (Set.univ.pi (fun _ : UnitI => Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine IsCompact.of_isClosed_subset hprod ?_ ?_
    · -- Show `ContinuousMap.toFun '' EffDistSet M` equals the closed set of constrained functions
      have heq : ContinuousMap.toFun '' EffDistSet M =
          {f : UnitI → ℝ | f ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 ∧
            ∀ x y : UnitI, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ M.F y.1 - M.F x.1} := by
        ext f; constructor
        · rintro ⟨G, hG, rfl⟩; exact hG
        · rintro ⟨hf1, hf2⟩
          have hf_cont : Continuous f := by
            rw [Metric.continuous_iff]
            intro x ε hε
            refine ⟨ε / B, div_pos hε hBpos, fun y hdist => ?_⟩
            rw [Real.dist_eq]
            have hlip : |f y - f x| ≤ B * |y.1 - x.1| := by
              rcases le_total x y with hxy | hyx
              · have h := hf2 x y hxy
                rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (show x.1 ≤ y.1 from hxy))]
                exact h.2.trans (hF_lip x y hxy)
              · have h := hf2 y x hyx
                rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (by linarith [show y.1 ≤ x.1 from hyx])]
                have := h.2.trans (hF_lip y x hyx)
                linarith
            have hdist' : |y.1 - x.1| < ε / B := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
            calc |f y - f x| ≤ B * |y.1 - x.1| := hlip
              _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist' hBpos
              _ = ε := mul_div_cancel₀ ε hBpos.ne'
          exact ⟨⟨f, hf_cont⟩, ⟨hf1, hf2⟩, rfl⟩
      rw [heq]
      have h1 : IsClosed {f : UnitI → ℝ | f ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1} :=
        isClosed_eq (continuous_apply _) continuous_const
      have h2 : IsClosed {f : UnitI → ℝ | ∀ x y : UnitI, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ M.F y.1 - M.F x.1} := by
        have hrw : {f : UnitI → ℝ | ∀ x y : UnitI, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ M.F y.1 - M.F x.1} =
            ⋂ (x : UnitI) (y : UnitI) (_ : x ≤ y),
              ({f : UnitI → ℝ | 0 ≤ f y - f x} ∩ {f : UnitI → ℝ | f y - f x ≤ M.F y.1 - M.F x.1}) := by
          ext f; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
        rw [hrw]
        exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
          (isClosed_le continuous_const ((continuous_apply y).sub (continuous_apply x))).inter
          (isClosed_le ((continuous_apply y).sub (continuous_apply x)) continuous_const)
      exact h1.inter h2
    · rintro f ⟨G, hG, rfl⟩ x _
      have h := hG.2 x ⟨1, right_mem_Icc.mpr zero_le_one⟩ x.2.2
      rw [hG.1, M.hF_1] at h
      have hFx := M.F_mem_Icc_Iic x.2.2
      change 0 ≤ G x ∧ G x ≤ 1
      exact ⟨by linarith [h.2, hFx.1], by linarith [h.1]⟩
  -- 2. Uniform equicontinuity (B-Lipschitz)
  have heqcont : Equicontinuous ((↑) : EffDistSet M → UnitI → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hε hBpos)) fun y hy ⟨G, hG⟩ => ?_
    rw [Real.dist_eq]
    have hlip : |G y - G x| ≤ B * |y.1 - x.1| := by
      rcases le_total x y with hxy | hyx
      · have h := hG.2 x y hxy
        rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (show x.1 ≤ y.1 from hxy))]
        exact h.2.trans (hF_lip x y hxy)
      · have h := hG.2 y x hyx
        rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (by linarith [show y.1 ≤ x.1 from hyx])]
        have := h.2.trans (hF_lip y x hyx)
        linarith
    have hdist' : |y.1 - x.1| < ε / B := by
      have hy' : dist y x < ε / B := Metric.mem_ball.mp hy
      simpa [Subtype.dist_eq, Real.dist_eq] using hy'
    change |G x - G y| < ε
    rw [abs_sub_comm]
    calc |G y - G x| ≤ B * |y.1 - x.1| := hlip
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist' hBpos
      _ = ε := mul_div_cancel₀ ε hBpos.ne'
  exact ArzelaAscoli.isCompact_of_equicontinuous (EffDistSet M) hpt_compact heqcont

/-- `EffDistSet M` is convex and closed under pointwise `min` and `max`. -/
lemma effDistSet_convex (M : Market) : Convex ℝ (EffDistSet M) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab
  refine ⟨?_, fun x y hxy => ?_⟩
  · change a * G₁ ⟨1, right_mem_Icc.mpr zero_le_one⟩ + b * G₂ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1
    rw [hG₁.1, hG₂.1]; linarith
  · have h1 := hG₁.2 x y hxy
    have h2 := hG₂.2 x y hxy
    change 0 ≤ (a * G₁ y + b * G₂ y) - (a * G₁ x + b * G₂ x) ∧
      (a * G₁ y + b * G₂ y) - (a * G₁ x + b * G₂ x) ≤ M.F y.1 - M.F x.1
    have hlin : (a * G₁ y + b * G₂ y) - (a * G₁ x + b * G₂ x) =
        a * (G₁ y - G₁ x) + b * (G₂ y - G₂ x) := by ring
    rw [hlin]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Pointwise maximum of two continuous maps on `UnitI`. -/
def maxC (G₁ G₂ : C(UnitI, ℝ)) : C(UnitI, ℝ) :=
  ⟨fun x => max (G₁ x) (G₂ x), G₁.continuous.max G₂.continuous⟩

/-- Pointwise minimum of two continuous maps on `UnitI`. -/
def minC (G₁ G₂ : C(UnitI, ℝ)) : C(UnitI, ℝ) :=
  ⟨fun x => min (G₁ x) (G₂ x), G₁.continuous.min G₂.continuous⟩

lemma effDistSet_maxC {M : Market} {G₁ G₂ : C(UnitI, ℝ)}
    (hG₁ : G₁ ∈ EffDistSet M) (hG₂ : G₂ ∈ EffDistSet M) :
    maxC G₁ G₂ ∈ EffDistSet M := by
  refine ⟨?_, fun x y hxy => ?_⟩
  · change max (G₁ ⟨1, _⟩) (G₂ ⟨1, _⟩) = 1
    rw [hG₁.1, hG₂.1, max_self]
  · have h1 := hG₁.2 x y hxy
    have h2 := hG₂.2 x y hxy
    change 0 ≤ max (G₁ y) (G₂ y) - max (G₁ x) (G₂ x) ∧
      max (G₁ y) (G₂ y) - max (G₁ x) (G₂ x) ≤ M.F y.1 - M.F x.1
    constructor
    · have : G₁ x ≤ G₁ y := by linarith [h1.1]
      have : G₂ x ≤ G₂ y := by linarith [h2.1]
      linarith [max_le_max ‹G₁ x ≤ G₁ y› ‹G₂ x ≤ G₂ y›]
    · rcases le_total (G₁ y) (G₂ y) with hle | hle
      · rw [max_eq_right hle]; linarith [le_max_right (G₁ x) (G₂ x), h2.2]
      · rw [max_eq_left hle]; linarith [le_max_left (G₁ x) (G₂ x), h1.2]

lemma effDistSet_minC {M : Market} {G₁ G₂ : C(UnitI, ℝ)}
    (hG₁ : G₁ ∈ EffDistSet M) (hG₂ : G₂ ∈ EffDistSet M) :
    minC G₁ G₂ ∈ EffDistSet M := by
  refine ⟨?_, fun x y hxy => ?_⟩
  · change min (G₁ ⟨1, _⟩) (G₂ ⟨1, _⟩) = 1
    rw [hG₁.1, hG₂.1, min_self]
  · have h1 := hG₁.2 x y hxy
    have h2 := hG₂.2 x y hxy
    change 0 ≤ min (G₁ y) (G₂ y) - min (G₁ x) (G₂ x) ∧
      min (G₁ y) (G₂ y) - min (G₁ x) (G₂ x) ≤ M.F y.1 - M.F x.1
    constructor
    · have : G₁ x ≤ G₁ y := by linarith [h1.1]
      have : G₂ x ≤ G₂ y := by linarith [h2.1]
      linarith [min_le_min ‹G₁ x ≤ G₁ y› ‹G₂ x ≤ G₂ y›]
    · rcases le_total (G₁ x) (G₂ x) with hle | hle
      · rw [min_eq_left hle]; linarith [min_le_left (G₁ y) (G₂ y), h1.2]
      · rw [min_eq_right hle]; linarith [min_le_right (G₁ y) (G₂ y), h2.2]

/-- Build a `StieltjesFunction ℝ` from a continuous monotone function on `ℝ`. -/
private noncomputable def stieltjesOfContMono (g : ℝ → ℝ) (hmono : Monotone g) (hcont : Continuous g) :
    StieltjesFunction ℝ where
  toFun := g
  mono' := hmono
  right_continuous' _ := (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- **Stieltjes / Radon–Nikodym Strategy Extraction**:
For every `M` with `M.m = 2` and every `G ∈ EffDistSet M`, there exists a genuine
`VisitStrategy M` `θ` whose seller-0 effective distribution equals `extendUnitI G` on `Iic 1`. -/
theorem exists_visitStrategy_of_effDist (M : Market) (hm : M.m = 2)
    {G : C(UnitI, ℝ)} (hG : G ∈ EffDistSet M) :
    ∃ θ : VisitStrategy M, ∀ v ≤ 1, effDist M θ 0 v = extendUnitI G v := by
  -- Define clamped continuous monotone functions on all of `ℝ`
  let clamp : ℝ → UnitI := fun v =>
    ⟨max 0 (min v 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclamp_mono : Monotone clamp := fun x y hxy =>
    max_le_max le_rfl (min_le_min hxy le_rfl)
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  let gFun : ℝ → ℝ := fun v => G (clamp v)
  let fFun : ℝ → ℝ := fun v => M.F (clamp v).1
  let hFun : ℝ → ℝ := fun v => fFun v - gFun v
  have hg_mono : Monotone gFun := fun x y hxy => by
    have h := (hG.2 (clamp x) (clamp y) (hclamp_mono hxy)).1; linarith
  have hf_mono : Monotone fFun := fun x y hxy =>
    M.F_monotoneOn_Iic (clamp x).2.2 (clamp y).2.2 (hclamp_mono hxy)
  have hh_mono : Monotone hFun := fun x y hxy => by
    have h := (hG.2 (clamp x) (clamp y) (hclamp_mono hxy)).2; dsimp only [hFun, fFun, gFun]; linarith
  have hg_cont : Continuous gFun := G.continuous.comp hclamp_cont
  have hf_cont : Continuous fFun :=
    M.F_continuousOn_Iic.comp_continuous (continuous_subtype_val.comp hclamp_cont) (fun v => (clamp v).2.2)
  have hh_cont : Continuous hFun := hf_cont.sub hg_cont
  let sG := stieltjesOfContMono gFun hg_mono hg_cont
  let sF := stieltjesOfContMono fFun hf_mono hf_cont
  let sH := stieltjesOfContMono hFun hh_mono hh_cont
  have hsF_eq : sG + sH = sF := by
    ext v; change gFun v + (fFun v - gFun v) = fFun v; ring
  have hle_meas : sG.measure ≤ sF.measure := by
    rw [← hsF_eq, sG.measure_add sH]
    exact Measure.le_iff.mpr fun s _ => le_self_add
  -- Identify `sF.measure` with `volume.withDensity (fun v => ENNReal.ofReal (Set.indicator (Icc M.a 1) M.f v))`
  let fInd : ℝ → ℝ := Set.indicator (Icc M.a 1) M.f
  have hfInd_meas : Measurable fInd := by
    have h1 : ContinuousOn M.f (Icc M.a 1) := M.hf_cont
    refine measurable_of_isOpen fun U hU => ?_
    have hpre : fInd ⁻¹' U = (Icc M.a 1 ∩ M.f ⁻¹' U) ∪ ((Icc M.a 1)ᶜ ∩ ((fun _ : ℝ => (0 : ℝ)) ⁻¹' U)) := by
      ext v; by_cases hv : v ∈ Icc M.a 1 <;> simp [fInd, hv]
    rw [hpre]
    obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp h1 U hU
    have h1m : MeasurableSet (Icc M.a 1 ∩ M.f ⁻¹' U) := by
      rw [inter_comm, hV_eq]; exact hV_open.measurableSet.inter measurableSet_Icc
    exact h1m.union (measurableSet_Icc.compl.inter (measurable_const hU.measurableSet))
  let dens : ℝ → ENNReal := fun v => ENNReal.ofReal (fInd v)
  have hdens_meas : Measurable dens := ENNReal.measurable_ofReal.comp hfInd_meas
  let μF : Measure ℝ := volume.withDensity dens
  have hμF_Ioc : ∀ x y : ℝ, μF (Ioc x y) = ENNReal.ofReal (fFun y - fFun x) := by
    intro x y
    rw [withDensity_apply _ measurableSet_Ioc]
    rcases le_total y x with hyx | hxy
    · rw [Ioc_eq_empty (not_lt.mpr hyx), setLIntegral_empty]
      have hle : fFun y ≤ fFun x := hf_mono hyx
      rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle)]
    · have hfInd_nn : ∀ v, 0 ≤ fInd v := fun v => by
        by_cases hv : v ∈ Icc M.a 1
        · simp [fInd, hv, (M.hf_pos v hv).le]
        · simp [fInd, hv]
      have hfInd_int : IntegrableOn fInd (Ioc x y) volume := by
        obtain ⟨B, _, hB⟩ := M.f_bddAbove
        refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
          hfInd_meas.aestronglyMeasurable ?_
        filter_upwards with v
        rw [Real.norm_of_nonneg (hfInd_nn v)]
        by_cases hv : v ∈ Icc M.a 1
        · simp [fInd, hv, hB v hv.2]
        · simp only [fInd, Set.indicator_of_notMem hv]
          exact le_trans (M.f_nonneg_Iic M.ha1.le) (hB M.a M.ha1.le)
      rw [← ofReal_integral_eq_lintegral_ofReal hfInd_int (Filter.Eventually.of_forall hfInd_nn)]
      congr 1
      rw [← intervalIntegral.integral_of_le hxy]
      -- Compute `∫ v in x..y, fInd v = fFun y - fFun x`
      have h0 : ∀ u ≤ 0, fFun u = 0 := fun u hu => by
        dsimp only [fFun, clamp]
        rw [min_eq_left (hu.trans zero_le_one), max_eq_left hu]
        exact M.hF_below 0 M.ha0
      have h1 : ∀ u, 1 ≤ u → fFun u = 1 := fun u hu => by
        dsimp only [fFun, clamp]
        rw [min_eq_right hu, max_eq_right zero_le_one]
        exact M.hF_1
      have hfInd_eq : ∀ v, fInd v = if v ∈ Icc (0 : ℝ) 1 then M.f v else 0 := by
        intro v; dsimp only [fInd]
        by_cases h1 : v ∈ Icc M.a 1
        · have h0' : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans h1.1, h1.2⟩
          simp [h1, h0']
        · rw [Set.indicator_of_notMem h1]
          split_ifs with h0'
          · have hlt : v < M.a := by
              by_contra hge; push Not at hge; exact h1 ⟨hge, h0'.2⟩
            exact (M.hf_below v hlt).symm
          · rfl
      -- Split integral over `[x, y]` into intersection with `[0, 1]`
      let x' := max 0 (min x 1)
      let y' := max 0 (min y 1)
      have hx'y' : x' ≤ y' := hclamp_mono hxy
      have hxx' : x ≤ x' ∨ x' < x := le_or_gt x x'
      have hI_eq : ∫ v in x..y, fInd v = ∫ v in x'..y', M.f v := by
        rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hx'y']
        have h1' : ∫ v in Ioc x y, fInd v = ∫ v in Ioc x y ∩ Icc (0 : ℝ) 1, M.f v := by
          rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
          rw [hfInd_eq v]; simp [Set.indicator]
        rw [h1']
        have hsymm : (Ioc x y ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc x' y' := by
          have hne0 : ∀ᵐ (v : ℝ) ∂volume, v ≠ 0 := by simp [ae_iff, measure_singleton]
          filter_upwards [hne0] with v hv0
          simp only [mem_inter_iff, mem_Ioc, mem_Icc, x', y']
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
            have hv0_pos : 0 < v := lt_of_le_of_ne h3 (Ne.symm hv0)
            exact ⟨max_lt hv0_pos (lt_of_le_of_lt (min_le_left _ _) h1),
                   le_max_of_le_right (le_min h2 h4)⟩
          · rintro ⟨h1, h2⟩
            have hv0_pos : 0 < v := lt_of_le_of_lt (le_max_left _ _) h1
            have hx_lt : x < v := by
              have hmin := lt_of_le_of_lt (le_max_right _ _) h1
              rcases le_total x 1 with hx1 | hx1
              · rwa [min_eq_left hx1] at hmin
              · rw [min_eq_right hx1] at hmin
                have hv1 : v ≤ 1 := h2.trans (max_le zero_le_one (min_le_right _ _))
                linarith
            have hv1 : v ≤ 1 := h2.trans (max_le zero_le_one (min_le_right _ _))
            have hvy : v ≤ y := by
              have hmax := h2
              rcases le_total 0 (min y 1) with h0m | h0m
              · rw [max_eq_right h0m] at hmax; exact hmax.trans (min_le_left _ _)
              · rw [max_eq_left h0m] at hmax; linarith
            exact ⟨⟨hx_lt, hvy⟩, ⟨hv0_pos.le, hv1⟩⟩
        exact MeasureTheory.setIntegral_congr_set hsymm
      rw [hI_eq, M.integral_f (max_le zero_le_one (min_le_right _ _))
        (max_le zero_le_one (min_le_right _ _))]
  have hsF_eq_μF : sF.measure = μF := by
    have hμF_fin : IsFiniteMeasure μF := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ]
      have hsub : ∫⁻ v in (univ : Set ℝ), dens v = ∫⁻ v in Ioc (0 : ℝ) 1, dens v := by
        have h0 : ∀ᵐ (v : ℝ) ∂volume, v ≠ 0 := by simp [ae_iff, measure_singleton]
        rw [← lintegral_indicator measurableSet_Ioc, Measure.restrict_univ]
        apply lintegral_congr_ae
        filter_upwards [h0] with v hv0
        by_cases hmem : v ∈ Ioc (0 : ℝ) 1
        · simp [Set.indicator, hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hnot : v ∉ Icc M.a 1 := fun h => hmem ⟨lt_of_le_of_ne (M.ha0.trans h.1) (Ne.symm hv0), h.2⟩
          simp [dens, fInd, hnot]
      rw [hsub, ← withDensity_apply _ measurableSet_Ioc, hμF_Ioc 0 1]
      exact ENNReal.ofReal_lt_top
    have hsF_fin : IsFiniteMeasure sF.measure := by
      constructor
      have hbot : Tendsto sF atBot (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Iic_mem_atBot (0 : ℝ)] with v hv
        change (0 : ℝ) = M.F (clamp v).1
        dsimp only [clamp]; rw [min_eq_left (hv.trans zero_le_one), max_eq_left hv]
        exact (M.hF_below 0 M.ha0).symm
      have htop : Tendsto sF atTop (𝓝 (1 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop (1 : ℝ)] with v hv
        change (1 : ℝ) = M.F (clamp v).1
        dsimp only [clamp]; rw [min_eq_right hv, max_eq_right zero_le_one]
        exact M.hF_1.symm
      rw [sF.measure_univ hbot htop]; exact ENNReal.ofReal_lt_top
    exact Measure.ext_of_Ioc sF.measure μF fun x y _ => by
      rw [sF.measure_Ioc, hμF_Ioc]; rfl
  have hμF_fin : IsFiniteMeasure μF := by
    rw [← hsF_eq_μF]
    constructor
    have hbot : Tendsto sF atBot (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iic_mem_atBot (0 : ℝ)] with v hv
      change (0 : ℝ) = M.F (clamp v).1
      dsimp only [clamp]; rw [min_eq_left (hv.trans zero_le_one), max_eq_left hv]
      exact (M.hF_below 0 M.ha0).symm
    have htop : Tendsto sF atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with v hv
      change (1 : ℝ) = M.F (clamp v).1
      dsimp only [clamp]; rw [min_eq_right hv, max_eq_right zero_le_one]
      exact M.hF_1.symm
    rw [sF.measure_univ hbot htop]; exact ENNReal.ofReal_lt_top
  have hle_μF : sG.measure ≤ μF := by rwa [← hsF_eq_μF]
  have hac : sG.measure ≪ μF := Measure.absolutelyContinuous_of_le hle_μF
  have hrn_le1 : sG.measure.rnDeriv μF ≤ᵐ[μF] 1 := Measure.rnDeriv_le_one_of_le hle_μF
  let θ0 : ℝ → ℝ := fun v => min 1 ((sG.measure.rnDeriv μF v).toReal)
  have hθ0_meas : Measurable θ0 :=
    measurable_const.min ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hθ0_nn : ∀ v, 0 ≤ θ0 v := fun v => le_min zero_le_one ENNReal.toReal_nonneg
  have hθ0_le1 : ∀ v, θ0 v ≤ 1 := fun v => min_le_left _ _
  let θ : VisitStrategy M :=
    { θ := fun j v => if j = 0 then θ0 v else 1 - θ0 v
      hmeas := fun j => by split_ifs; exact hθ0_meas; exact measurable_const.sub hθ0_meas
      hnonneg := fun j v => by split_ifs; exact hθ0_nn v; linarith [hθ0_le1 v]
      hsum := fun v _ => by
        have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin_eq_zero_or_rivalIdx M hm j
        rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm]
        simp only [ite_true, ite_eq_right_iff.mpr (fun h => absurd h (rivalIdx_ne_zero M))]
        ring }
  refine ⟨θ, fun v hv1 => ?_⟩
  -- Compute `∫ u in v..1, θ0 u * M.f u = 1 - extendUnitI G v`
  have hI_eq : ∫ u in v..1, θ0 u * M.f u = 1 - gFun v := by
    have hnn : ∀ u ∈ Ioc v 1, 0 ≤ θ0 u * M.f u := fun u hu =>
      mul_nonneg (hθ0_nn u) (M.f_nonneg_Iic hu.2)
    rw [intervalIntegral.integral_of_le hv1]
    have hint : IntegrableOn (fun u => θ0 u * M.f u) (Ioc v 1) volume :=
      (θ.mul_f_intervalIntegrable 0 hv1 le_rfl).1
    have hofReal : ENNReal.ofReal (∫ u in Ioc v 1, θ0 u * M.f u) =
        ∫⁻ u in Ioc v 1, ENNReal.ofReal (θ0 u * M.f u) :=
      ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn))
    have hdens_eq : ∫⁻ u in Ioc v 1, ENNReal.ofReal (θ0 u * M.f u) = sG.measure (Ioc v 1) := by
      have h1 : sG.measure (Ioc v 1) = ∫⁻ u in Ioc v 1, sG.measure.rnDeriv μF u ∂μF := by
        rw [← withDensity_apply _ measurableSet_Ioc, Measure.withDensity_rnDeriv_eq _ _ hac]
      rw [h1]
      have h2 : ∫⁻ u in Ioc v 1, sG.measure.rnDeriv μF u ∂μF =
          ∫⁻ u in Ioc v 1, ENNReal.ofReal (θ0 u) ∂μF := by
        apply setLIntegral_congr_fun_ae measurableSet_Ioc
        filter_upwards [hrn_le1] with u hu _
        have hlt_top : sG.measure.rnDeriv μF u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
        have hle1 : (sG.measure.rnDeriv μF u).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
        dsimp only [θ0]
        rw [min_eq_right hle1, ENNReal.ofReal_toReal hlt_top]
      have hθ0_enn_meas : Measurable (fun u => ENNReal.ofReal (θ0 u)) :=
        ENNReal.measurable_ofReal.comp hθ0_meas
      rw [h2]
      symm
      change ∫⁻ u in Ioc v 1, ENNReal.ofReal (θ0 u) ∂(volume.withDensity dens) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hθ0_enn_meas measurableSet_Ioc]
      symm
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      dsimp only [Pi.mul_apply, dens, fInd]
      by_cases hu_a : u ∈ Icc M.a 1
      · rw [Set.indicator_of_mem hu_a, mul_comm, ENNReal.ofReal_mul (M.hf_pos u hu_a).le]
      · rw [Set.indicator_of_notMem hu_a]
        have hlt : u < M.a := by
          by_contra hge; push Not at hge; exact hu_a ⟨hge, hu.2⟩
        rw [M.hf_below u hlt, mul_zero, ENNReal.ofReal_zero, zero_mul]
    rw [sG.measure_Ioc] at hdens_eq
    have hdens_eq' : ∫⁻ u in Ioc v 1, ENNReal.ofReal (θ0 u * M.f u) = ENNReal.ofReal (gFun 1 - gFun v) :=
      hdens_eq
    have hg1 : gFun 1 = 1 := by
      dsimp only [gFun, clamp]
      have : (⟨max 0 (min (1 : ℝ) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ : UnitI) =
          ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by ext; norm_num
      rw [this, hG.1]
    rw [hg1] at hdens_eq'
    have hnn_int : 0 ≤ ∫ u in Ioc v 1, θ0 u * M.f u :=
      setIntegral_nonneg measurableSet_Ioc hnn
    have hnn_rhs : 0 ≤ 1 - gFun v := by
      have := hg_mono hv1; rw [hg1] at this; linarith
    have heq := hofReal.trans hdens_eq'
    rwa [ENNReal.ofReal_eq_ofReal_iff hnn_int hnn_rhs] at heq
  unfold effDist
  change 1 - ∫ u in v..1, θ0 u * M.f u = extendUnitI G v
  rw [hI_eq]
  unfold extendUnitI gFun clamp
  ring

/-! ### Section 3: Unconditional Existence of SR Continuations for Duopoly Asking Prices -/

section DuopolyAPExistence

/-- Exogenous-`(x₁, x₂)` duopoly asking-price potential on `G ∈ C(UnitI, ℝ)` (where `G = F₀`
and `1 + F - G = F₁`). -/
noncomputable def apExogPot (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ) (G : C(UnitI, ℝ)) : ℝ :=
  (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G v))
  + (∫ v in p₁.β..1, (1 - (extendUnitI G v) ^ M.n))
  + (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI G v - M.F v))
  + (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G v) ^ M.n))

lemma extendUnitI_continuous (G : C(UnitI, ℝ)) : Continuous (extendUnitI G) :=
  G.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

lemma extendUnitI_dist_le (G₁ G₂ : C(UnitI, ℝ)) (v : ℝ) :
    |extendUnitI G₁ v - extendUnitI G₂ v| ≤ dist G₁ G₂ := by
  unfold extendUnitI
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

lemma continuous_apExogPot (M : Market) (p₁ p₂ : APParam) :
    Continuous (fun q : (ℝ × ℝ) × C(UnitI, ℝ) => apExogPot M p₁ p₂ q.1.1 q.1.2 q.2) := by
  -- Show each of the 4 integrals is continuous as a function of `G : C(UnitI, ℝ)`
  have hI_lin : ∀ (a b : ℝ) (hab : a ≤ b) (c : ℝ → ℝ) (hc : ContinuousOn c (Icc a b)),
      Continuous (fun G : C(UnitI, ℝ) => ∫ v in a..b, (c v + extendUnitI G v)) := by
    intro a b hab c hc
    rw [Metric.continuous_iff]
    intro G ε hε
    refine ⟨ε / (b - a + 1), div_pos hε (by linarith), fun G' hdist => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun v => c v + extendUnitI G' v) volume a b :=
      (hc.add (extendUnitI_continuous G').continuousOn).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun v => c v + extendUnitI G v) volume a b :=
      (hc.add (extendUnitI_continuous G).continuousOn).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc |∫ v in a..b, ((c v + extendUnitI G' v) - (c v + extendUnitI G v))|
        ≤ ∫ v in a..b, |(c v + extendUnitI G' v) - (c v + extendUnitI G v)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, dist G' G := by
          apply intervalIntegral.integral_mono_on hab (hi1.sub hi2).abs intervalIntegrable_const
          intro v _
          have : (c v + extendUnitI G' v) - (c v + extendUnitI G v) = extendUnitI G' v - extendUnitI G v := by ring
          rw [this]; exact extendUnitI_dist_le G' G v
      _ = (b - a) * dist G' G := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (b - a + 1) * dist G' G := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (b - a + 1) * (ε / (b - a + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hI_lin_sub : ∀ (a b : ℝ) (hab : a ≤ b),
      Continuous (fun G : C(UnitI, ℝ) => ∫ v in a..b, (1 - extendUnitI G v)) := by
    intro a b hab
    have heq : (fun G : C(UnitI, ℝ) => ∫ v in a..b, (1 - extendUnitI G v)) =
        (fun G : C(UnitI, ℝ) => -(∫ v in a..b, ((-1 : ℝ) + extendUnitI G v))) := by
      ext G; rw [← intervalIntegral.integral_neg]; congr 1; ext v; ring
    rw [heq]; exact (hI_lin a b hab (fun _ => -1) continuousOn_const).neg
  have hI_pow : ∀ (a b : ℝ) (hab : a ≤ b) (hb1 : b ≤ 1) (s : ℝ) (c : ℝ → ℝ)
      (hc : ContinuousOn c (Icc a b)),
      Continuous (fun G : C(UnitI, ℝ) => ∫ v in a..b, (1 - (c v + s * extendUnitI G v) ^ M.n)) := by
    intro a b hab hb1 s c hc
    rw [Metric.continuous_iff]
    intro G ε hε
    obtain ⟨B0, hB0⟩ := isCompact_Icc.bddAbove_image (hc.abs)
    let M0 : ℝ := max (B0 + |s| * (‖G‖ + 1)) 1
    have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let L : ℝ := (M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * (b - a + 1)
    have hL_pos : 0 < L := by
      have hn := M.n_pos_real; positivity
    refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun G' hdist => ?_⟩
    have hdist1 : dist G' G < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist2 : dist G' G < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
    have hi1 : IntervalIntegrable (fun v => 1 - (c v + s * extendUnitI G' v) ^ M.n) volume a b :=
      (continuousOn_const.sub ((hc.add (continuousOn_const.mul (extendUnitI_continuous G').continuousOn)).pow M.n)).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun v => 1 - (c v + s * extendUnitI G v) ^ M.n) volume a b :=
      (continuousOn_const.sub ((hc.add (continuousOn_const.mul (extendUnitI_continuous G).continuousOn)).pow M.n)).intervalIntegrable_of_Icc hab
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hbound : ∀ v ∈ Icc a b,
        |(1 - (c v + s * extendUnitI G' v) ^ M.n) - (1 - (c v + s * extendUnitI G v) ^ M.n)| ≤
          (M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * dist G' G := by
      intro v hv
      set x1 := c v + s * extendUnitI G' v
      set x2 := c v + s * extendUnitI G v
      have hcv : |c v| ≤ B0 := hB0 ⟨v, hv, rfl⟩
      have hGv : |extendUnitI G v| ≤ ‖G‖ := by
        unfold extendUnitI
        exact ContinuousMap.norm_coe_le_norm G _
      have hG'v : |extendUnitI G' v| ≤ ‖G‖ + 1 := by
        have hd := extendUnitI_dist_le G' G v
        linarith [abs_sub_abs_le_abs_sub (extendUnitI G' v) (extendUnitI G v)]
      have hx1 : |x1| ≤ M0 := by
        calc |x1| ≤ |c v| + |s * extendUnitI G' v| := abs_add_le _ _
          _ = |c v| + |s| * |extendUnitI G' v| := by rw [abs_mul]
          _ ≤ B0 + |s| * (‖G‖ + 1) := by nlinarith [abs_nonneg s]
          _ ≤ M0 := le_max_left _ _
      have hx2 : |x2| ≤ M0 := by
        calc |x2| ≤ |c v| + |s * extendUnitI G v| := abs_add_le _ _
          _ = |c v| + |s| * |extendUnitI G v| := by rw [abs_mul]
          _ ≤ B0 + |s| * (‖G‖ + 1) := by nlinarith [abs_nonneg s]
          _ ≤ M0 := le_max_left _ _
      have hdiff_pow : |x2 ^ M.n - x1 ^ M.n| ≤ (M.n : ℝ) * M0 ^ (M.n - 1) * |x2 - x1| := by
        have hgeom := geom_sum₂_mul x2 x1 M.n
        rw [← hgeom, abs_mul]
        have hsum_le : |∑ k ∈ Finset.range M.n, x2 ^ k * x1 ^ (M.n - 1 - k)| ≤
            (M.n : ℝ) * M0 ^ (M.n - 1) := by
          calc |∑ k ∈ Finset.range M.n, x2 ^ k * x1 ^ (M.n - 1 - k)|
              ≤ ∑ k ∈ Finset.range M.n, |x2 ^ k * x1 ^ (M.n - 1 - k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range M.n, M0 ^ (M.n - 1) := by
                apply Finset.sum_le_sum; intro k hk
                rw [Finset.mem_range] at hk
                rw [abs_mul, abs_pow, abs_pow]
                calc |x2| ^ k * |x1| ^ (M.n - 1 - k)
                    ≤ M0 ^ k * M0 ^ (M.n - 1 - k) :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx2 k)
                        (pow_le_pow_left₀ (abs_nonneg _) hx1 _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM0_pos.le _)
                  _ = M0 ^ (M.n - 1) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            _ = (M.n : ℝ) * M0 ^ (M.n - 1) := by simp
        exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      have hsub_eq : (1 - x1 ^ M.n) - (1 - x2 ^ M.n) = x2 ^ M.n - x1 ^ M.n := by ring
      rw [hsub_eq]
      have hx21 : |x2 - x1| ≤ (|s| + 1) * dist G' G := by
        have : x2 - x1 = -s * (extendUnitI G' v - extendUnitI G v) := by dsimp [x1, x2]; ring
        rw [this, abs_mul, abs_neg]
        calc |s| * |extendUnitI G' v - extendUnitI G v|
            ≤ |s| * dist G' G := mul_le_mul_of_nonneg_left (extendUnitI_dist_le G' G v) (abs_nonneg _)
          _ ≤ (|s| + 1) * dist G' G := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      calc |x2 ^ M.n - x1 ^ M.n|
          ≤ (M.n : ℝ) * M0 ^ (M.n - 1) * |x2 - x1| := hdiff_pow
        _ ≤ (M.n : ℝ) * M0 ^ (M.n - 1) * ((|s| + 1) * dist G' G) :=
            mul_le_mul_of_nonneg_left hx21 (by positivity)
        _ = (M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * dist G' G := by ring
    calc |∫ v in a..b, ((1 - (c v + s * extendUnitI G' v) ^ M.n) - (1 - (c v + s * extendUnitI G v) ^ M.n))|
        ≤ ∫ v in a..b, |(1 - (c v + s * extendUnitI G' v) ^ M.n) - (1 - (c v + s * extendUnitI G v) ^ M.n)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, ((M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * dist G' G) :=
          intervalIntegral.integral_mono_on hab (hi1.sub hi2).abs intervalIntegrable_const hbound
      _ = (b - a) * ((M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * dist G' G) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ L * dist G' G := by
          dsimp only [L]; nlinarith [show 0 ≤ (M.n : ℝ) * M0 ^ (M.n - 1) * (|s| + 1) * dist G' G by positivity]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist2 hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  unfold apExogPot
  have hc1 : Continuous (fun q : (ℝ × ℝ) × C(UnitI, ℝ) =>
      (M.n : ℝ) * q.1.1 * ∫ v in p₁.r..p₁.β, (1 - extendUnitI q.2 v)) :=
    (continuous_const.mul (continuous_fst.comp continuous_fst)).mul
      ((hI_lin_sub p₁.r p₁.β p₁.hrβ).comp continuous_snd)
  have hc2 : Continuous (fun q : (ℝ × ℝ) × C(UnitI, ℝ) =>
      ∫ v in p₁.β..1, (1 - (extendUnitI q.2 v) ^ M.n)) := by
    have h := hI_pow p₁.β 1 p₁.hβ1 le_rfl 1 (fun _ => 0) continuousOn_const
    refine (h.comp continuous_snd).congr fun q => ?_
    simp
  have hc3 : Continuous (fun q : (ℝ × ℝ) × C(UnitI, ℝ) =>
      (M.n : ℝ) * q.1.2 * ∫ v in p₂.r..p₂.β, (extendUnitI q.2 v - M.F v)) := by
    have h := hI_lin p₂.r p₂.β p₂.hrβ (fun v => -M.F v)
      (M.F_continuousOn_Iic.mono (fun v (hv : v ∈ Icc p₂.r p₂.β) => hv.2.trans p₂.hβ1)).neg
    have h' : Continuous (fun G : C(UnitI, ℝ) => ∫ v in p₂.r..p₂.β, (extendUnitI G v - M.F v)) :=
      h.congr fun G => by congr 1; ext v; ring
    exact (continuous_const.mul (continuous_snd.comp continuous_fst)).mul (h'.comp continuous_snd)
  have hc4 : Continuous (fun q : (ℝ × ℝ) × C(UnitI, ℝ) =>
      ∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI q.2 v) ^ M.n)) := by
    have h := hI_pow p₂.β 1 p₂.hβ1 le_rfl (-1) (fun v => 1 + M.F v)
      (continuousOn_const.add (M.F_continuousOn_Iic.mono Icc_subset_Iic_self))
    refine (h.comp continuous_snd).congr fun q => ?_
    exact intervalIntegral.integral_congr fun v _ => by ring
  exact ((hc1.add hc2).add hc3).add hc4

/-- Concavity of `apExogPot M p₁ p₂ x₁ x₂` on `EffDistSet M`. -/
lemma apExogPot_concave (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ)
    {G₁ G₂ : C(UnitI, ℝ)} (hG₁ : G₁ ∈ EffDistSet M) (hG₂ : G₂ ∈ EffDistSet M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * apExogPot M p₁ p₂ x₁ x₂ G₁ + t * apExogPot M p₁ p₂ x₁ x₂ G₂ ≤
      apExogPot M p₁ p₂ x₁ x₂ ((1 - t) • G₁ + t • G₂) := by
  let Gm : C(UnitI, ℝ) := (1 - t) • G₁ + t • G₂
  have hGm_eq : ∀ v, extendUnitI Gm v = (1 - t) * extendUnitI G₁ v + t * extendUnitI G₂ v :=
    fun _ => rfl
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun y : ℝ => y ^ M.n) := convexOn_pow M.n
  have hpow_le : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 →
      ((1 - t) * y1 + t * y2) ^ M.n ≤ (1 - t) * y1 ^ M.n + t * y2 ^ M.n := by
    intro y1 y2 hy1 hy2
    simpa [smul_eq_mul] using hconv.2 hy1 hy2 (sub_nonneg.mpr ht1) ht0 (by ring)
  -- Linear pieces are exact equalities
  have hL1 : (1 - t) * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₁ v)) +
      t * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₂ v)) =
      ∫ v in p₁.r..p₁.β, (1 - extendUnitI Gm v) := by
    have hi1 : IntervalIntegrable (fun v => 1 - extendUnitI G₁ v) volume p₁.r p₁.β :=
      (continuousOn_const.sub (extendUnitI_continuous G₁).continuousOn).intervalIntegrable_of_Icc p₁.hrβ
    have hi2 : IntervalIntegrable (fun v => 1 - extendUnitI G₂ v) volume p₁.r p₁.β :=
      (continuousOn_const.sub (extendUnitI_continuous G₂).continuousOn).intervalIntegrable_of_Icc p₁.hrβ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_congr; intro v _
    dsimp only; rw [hGm_eq v]; ring
  have hL2 : (1 - t) * (∫ v in p₂.r..p₂.β, (extendUnitI G₁ v - M.F v)) +
      t * (∫ v in p₂.r..p₂.β, (extendUnitI G₂ v - M.F v)) =
      ∫ v in p₂.r..p₂.β, (extendUnitI Gm v - M.F v) := by
    have hFc : ContinuousOn M.F (Icc p₂.r p₂.β) :=
      M.F_continuousOn_Iic.mono (fun v (hv : v ∈ Icc p₂.r p₂.β) => hv.2.trans p₂.hβ1)
    have hi1 : IntervalIntegrable (fun v => extendUnitI G₁ v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous G₁).continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    have hi2 : IntervalIntegrable (fun v => extendUnitI G₂ v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous G₂).continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_congr; intro v _
    dsimp only; rw [hGm_eq v]; ring
  -- Concave pieces
  have hC1 : (1 - t) * (∫ v in p₁.β..1, (1 - (extendUnitI G₁ v) ^ M.n)) +
      t * (∫ v in p₁.β..1, (1 - (extendUnitI G₂ v) ^ M.n)) ≤
      ∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n) := by
    have hi1 : IntervalIntegrable (fun v => 1 - (extendUnitI G₁ v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous G₁).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    have hi2 : IntervalIntegrable (fun v => 1 - (extendUnitI G₂ v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous G₂).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    have him : IntervalIntegrable (fun v => 1 - (extendUnitI Gm v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous Gm).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on p₁.hβ1 ((hi1.const_mul _).add (hi2.const_mul _)) him
    intro v hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₁.hβ0.trans hv.1, hv.2⟩
    have hy1 : 0 ≤ extendUnitI G₁ v := (M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₁ hv01).1
    have hy2 : 0 ≤ extendUnitI G₂ v := (M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₂ hv01).1
    rw [hGm_eq v]; linarith [hpow_le hy1 hy2]
  have hC2 : (1 - t) * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n)) +
      t * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n)) ≤
      ∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) := by
    have hFc : ContinuousOn M.F (Icc p₂.β 1) := M.F_continuousOn_Iic.mono Icc_subset_Iic_self
    have hi1 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₁).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    have hi2 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₂).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    have him : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous Gm).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on p₂.hβ1 ((hi1.const_mul _).add (hi2.const_mul _)) him
    intro v hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₂.hβ0.trans hv.1, hv.2⟩
    have hy1 : 0 ≤ 1 + M.F v - extendUnitI G₁ v := by
      linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₁ hv01).2]
    have hy2 : 0 ≤ 1 + M.F v - extendUnitI G₂ v := by
      linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₂ hv01).2]
    have hmix : 1 + M.F v - extendUnitI Gm v =
        (1 - t) * (1 + M.F v - extendUnitI G₁ v) + t * (1 + M.F v - extendUnitI G₂ v) := by
      rw [hGm_eq v]; ring
    rw [hmix]; linarith [hpow_le hy1 hy2]
  unfold apExogPot
  change _ ≤ (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI Gm v))
    + (∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n))
    + (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI Gm v - M.F v))
    + (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n))
  rw [← hL1, ← hL2]
  linarith

/-- Strict midpoint concavity of `apExogPot` whenever `G₁, G₂` differ on `[min p₁.β p₂.β, 1]`. -/
lemma apExogPot_strict_midpoint (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ)
    {G₁ G₂ : C(UnitI, ℝ)} (hG₁ : G₁ ∈ EffDistSet M) (hG₂ : G₂ ∈ EffDistSet M)
    (hdiff : ∃ v ∈ Icc (min p₁.β p₂.β) 1, extendUnitI G₁ v ≠ extendUnitI G₂ v) :
    (1 / 2 : ℝ) * apExogPot M p₁ p₂ x₁ x₂ G₁ + (1 / 2 : ℝ) * apExogPot M p₁ p₂ x₁ x₂ G₂ <
      apExogPot M p₁ p₂ x₁ x₂ ((1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂) := by
  let Gm : C(UnitI, ℝ) := (1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂
  have hGm_eq : ∀ v, extendUnitI Gm v = (1 / 2 : ℝ) * extendUnitI G₁ v + (1 / 2 : ℝ) * extendUnitI G₂ v :=
    fun _ => rfl
  have hstrict_pow : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 → y1 ≠ y2 →
      ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) ^ M.n < (1 / 2 : ℝ) * y1 ^ M.n + (1 / 2 : ℝ) * y2 ^ M.n := by
    intro y1 y2 hy1 hy2 hne
    have hsc := strictConvexOn_pow M.hn
    simpa [smul_eq_mul] using hsc.2 hy1 hy2 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpow_le : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 →
      ((1 / 2 : ℝ) * y1 + (1 / 2 : ℝ) * y2) ^ M.n ≤ (1 / 2 : ℝ) * y1 ^ M.n + (1 / 2 : ℝ) * y2 ^ M.n := by
    intro y1 y2 hy1 hy2
    simpa [smul_eq_mul] using (convexOn_pow M.n).2 hy1 hy2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨v0, hv0, hne0⟩ := hdiff
  have hv0_lt1 : v0 < 1 := by
    refine lt_of_le_of_ne hv0.2 ?_
    intro h1; subst h1
    rw [extendUnitI_eq (right_mem_Icc.mpr zero_le_one), extendUnitI_eq (right_mem_Icc.mpr zero_le_one),
        hG₁.1, hG₂.1] at hne0
    exact hne0 rfl
  -- Linear pieces equal
  have hL1 : (1 / 2 : ℝ) * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₁ v)) +
      (1 / 2 : ℝ) * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₂ v)) =
      ∫ v in p₁.r..p₁.β, (1 - extendUnitI Gm v) := by
    have hi1 : IntervalIntegrable (fun v => 1 - extendUnitI G₁ v) volume p₁.r p₁.β :=
      (continuousOn_const.sub (extendUnitI_continuous G₁).continuousOn).intervalIntegrable_of_Icc p₁.hrβ
    have hi2 : IntervalIntegrable (fun v => 1 - extendUnitI G₂ v) volume p₁.r p₁.β :=
      (continuousOn_const.sub (extendUnitI_continuous G₂).continuousOn).intervalIntegrable_of_Icc p₁.hrβ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_congr; intro v _; dsimp only; rw [hGm_eq v]; ring
  have hL2 : (1 / 2 : ℝ) * (∫ v in p₂.r..p₂.β, (extendUnitI G₁ v - M.F v)) +
      (1 / 2 : ℝ) * (∫ v in p₂.r..p₂.β, (extendUnitI G₂ v - M.F v)) =
      ∫ v in p₂.r..p₂.β, (extendUnitI Gm v - M.F v) := by
    have hFc : ContinuousOn M.F (Icc p₂.r p₂.β) :=
      M.F_continuousOn_Iic.mono (fun v (hv : v ∈ Icc p₂.r p₂.β) => hv.2.trans p₂.hβ1)
    have hi1 : IntervalIntegrable (fun v => extendUnitI G₁ v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous G₁).continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    have hi2 : IntervalIntegrable (fun v => extendUnitI G₂ v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous G₂).continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_congr; intro v _; dsimp only; rw [hGm_eq v]; ring
  -- Weak inequalities for both concave terms, strict for whichever `p_j.β ≤ v0`
  have hC1_le : (1 / 2 : ℝ) * (∫ v in p₁.β..1, (1 - (extendUnitI G₁ v) ^ M.n)) +
      (1 / 2 : ℝ) * (∫ v in p₁.β..1, (1 - (extendUnitI G₂ v) ^ M.n)) ≤
      ∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n) := by
    have hi1 : IntervalIntegrable (fun v => 1 - (extendUnitI G₁ v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous G₁).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    have hi2 : IntervalIntegrable (fun v => 1 - (extendUnitI G₂ v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous G₂).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    have him : IntervalIntegrable (fun v => 1 - (extendUnitI Gm v) ^ M.n) volume p₁.β 1 :=
      (continuousOn_const.sub ((extendUnitI_continuous Gm).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on p₁.hβ1 ((hi1.const_mul _).add (hi2.const_mul _)) him
    intro v hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₁.hβ0.trans hv.1, hv.2⟩
    rw [hGm_eq v]
    linarith [hpow_le ((M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₁ hv01).1)
      ((M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₂ hv01).1)]
  have hC2_le : (1 / 2 : ℝ) * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n)) +
      (1 / 2 : ℝ) * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n)) ≤
      ∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) := by
    have hFc : ContinuousOn M.F (Icc p₂.β 1) := M.F_continuousOn_Iic.mono Icc_subset_Iic_self
    have hi1 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₁).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    have hi2 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₂).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    have him : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) volume p₂.β 1 :=
      (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous Gm).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on p₂.hβ1 ((hi1.const_mul _).add (hi2.const_mul _)) him
    intro v hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₂.hβ0.trans hv.1, hv.2⟩
    have hmix : 1 + M.F v - extendUnitI Gm v =
        (1 / 2 : ℝ) * (1 + M.F v - extendUnitI G₁ v) + (1 / 2 : ℝ) * (1 + M.F v - extendUnitI G₂ v) := by
      rw [hGm_eq v]; ring
    have hy1 : 0 ≤ 1 + M.F v - extendUnitI G₁ v := by
      linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₁ hv01).2]
    have hy2 : 0 ≤ 1 + M.F v - extendUnitI G₂ v := by
      linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₂ hv01).2]
    rw [hmix]
    linarith [hpow_le hy1 hy2]
  rcases le_or_gt p₁.β p₂.β with hβ12 | hβ21
  · have hv0_ge : p₁.β ≤ v0 := by have h := hv0.1; rwa [min_eq_left hβ12] at h
    have hβ1_lt1 : p₁.β < 1 := lt_of_le_of_lt hv0_ge hv0_lt1
    have hC1_lt : (1 / 2 : ℝ) * (∫ v in p₁.β..1, (1 - (extendUnitI G₁ v) ^ M.n)) +
        (1 / 2 : ℝ) * (∫ v in p₁.β..1, (1 - (extendUnitI G₂ v) ^ M.n)) <
        ∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n) := by
      let δ : ℝ → ℝ := fun v => (1 - (extendUnitI Gm v) ^ M.n) -
        ((1 / 2 : ℝ) * (1 - (extendUnitI G₁ v) ^ M.n) + (1 / 2 : ℝ) * (1 - (extendUnitI G₂ v) ^ M.n))
      have hδ_cont : ContinuousOn δ (Icc p₁.β 1) := by
        dsimp only [δ]
        exact (continuousOn_const.sub ((extendUnitI_continuous Gm).continuousOn.pow M.n)).sub
          ((continuousOn_const.mul (continuousOn_const.sub ((extendUnitI_continuous G₁).continuousOn.pow M.n))).add
           (continuousOn_const.mul (continuousOn_const.sub ((extendUnitI_continuous G₂).continuousOn.pow M.n))))
      have hδ_nn : ∀ v ∈ Ioc p₁.β 1, 0 ≤ δ v := fun v hv => by
        have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₁.hβ0.trans hv.1.le, hv.2⟩
        dsimp only [δ]; rw [hGm_eq v]
        linarith [hpow_le ((M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₁ hv01).1)
          ((M.F_mem_Icc_Iic hv.2).1.trans (extendUnitI_mem_Icc hG₂ hv01).1)]
      have hδ_pos : 0 < δ v0 := by
        have hv01 : v0 ∈ Icc (0 : ℝ) 1 := ⟨p₁.hβ0.trans hv0_ge, hv0.2⟩
        dsimp only [δ]; rw [hGm_eq v0]
        linarith [hstrict_pow ((M.F_mem_Icc_Iic hv0.2).1.trans (extendUnitI_mem_Icc hG₁ hv01).1)
          ((M.F_mem_Icc_Iic hv0.2).1.trans (extendUnitI_mem_Icc hG₂ hv01).1) hne0]
      have hint_pos := intervalIntegral.integral_pos hβ1_lt1 hδ_cont hδ_nn ⟨v0, ⟨hv0_ge, hv0.2⟩, hδ_pos⟩
      have hi1 : IntervalIntegrable (fun v => 1 - (extendUnitI G₁ v) ^ M.n) volume p₁.β 1 :=
        (continuousOn_const.sub ((extendUnitI_continuous G₁).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
      have hi2 : IntervalIntegrable (fun v => 1 - (extendUnitI G₂ v) ^ M.n) volume p₁.β 1 :=
        (continuousOn_const.sub ((extendUnitI_continuous G₂).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
      have him : IntervalIntegrable (fun v => 1 - (extendUnitI Gm v) ^ M.n) volume p₁.β 1 :=
        (continuousOn_const.sub ((extendUnitI_continuous Gm).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
      dsimp only [δ] at hint_pos
      rw [intervalIntegral.integral_sub him ((hi1.const_mul _).add (hi2.const_mul _)),
          intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_pos
      linarith
    unfold apExogPot
    change _ < (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI Gm v))
      + (∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n))
      + (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI Gm v - M.F v))
      + (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n))
    rw [← hL1, ← hL2]
    linarith
  · have hv0_ge : p₂.β ≤ v0 := by have h := hv0.1; rwa [min_eq_right hβ21.le] at h
    have hβ2_lt1 : p₂.β < 1 := lt_of_le_of_lt hv0_ge hv0_lt1
    have hC2_lt : (1 / 2 : ℝ) * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n)) +
        (1 / 2 : ℝ) * (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n)) <
        ∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) := by
      have hFc : ContinuousOn M.F (Icc p₂.β 1) := M.F_continuousOn_Iic.mono Icc_subset_Iic_self
      let δ : ℝ → ℝ := fun v => (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) -
        ((1 / 2 : ℝ) * (1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n) +
         (1 / 2 : ℝ) * (1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n))
      have hδ_cont : ContinuousOn δ (Icc p₂.β 1) := by
        dsimp only [δ]
        exact (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous Gm).continuousOn).pow M.n)).sub
          ((continuousOn_const.mul (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₁).continuousOn).pow M.n))).add
           (continuousOn_const.mul (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₂).continuousOn).pow M.n))))
      have hδ_nn : ∀ v ∈ Ioc p₂.β 1, 0 ≤ δ v := fun v hv => by
        have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₂.hβ0.trans hv.1.le, hv.2⟩
        have hmix : 1 + M.F v - extendUnitI Gm v =
            (1 / 2 : ℝ) * (1 + M.F v - extendUnitI G₁ v) + (1 / 2 : ℝ) * (1 + M.F v - extendUnitI G₂ v) := by
          rw [hGm_eq v]; ring
        have hy1 : 0 ≤ 1 + M.F v - extendUnitI G₁ v := by
          linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₁ hv01).2]
        have hy2 : 0 ≤ 1 + M.F v - extendUnitI G₂ v := by
          linarith [(M.F_mem_Icc_Iic hv.2).1, (extendUnitI_mem_Icc hG₂ hv01).2]
        dsimp only [δ]; rw [hmix]
        linarith [hpow_le hy1 hy2]
      have hδ_pos : 0 < δ v0 := by
        have hv01 : v0 ∈ Icc (0 : ℝ) 1 := ⟨p₂.hβ0.trans hv0_ge, hv0.2⟩
        have hmix : 1 + M.F v0 - extendUnitI Gm v0 =
            (1 / 2 : ℝ) * (1 + M.F v0 - extendUnitI G₁ v0) + (1 / 2 : ℝ) * (1 + M.F v0 - extendUnitI G₂ v0) := by
          rw [hGm_eq v0]; ring
        have hne' : 1 + M.F v0 - extendUnitI G₁ v0 ≠ 1 + M.F v0 - extendUnitI G₂ v0 := fun h => hne0 (by linarith)
        have hy1 : 0 ≤ 1 + M.F v0 - extendUnitI G₁ v0 := by
          linarith [(M.F_mem_Icc_Iic hv0.2).1, (extendUnitI_mem_Icc hG₁ hv01).2]
        have hy2 : 0 ≤ 1 + M.F v0 - extendUnitI G₂ v0 := by
          linarith [(M.F_mem_Icc_Iic hv0.2).1, (extendUnitI_mem_Icc hG₂ hv01).2]
        dsimp only [δ]; rw [hmix]
        linarith [hstrict_pow hy1 hy2 hne']
      have hint_pos := intervalIntegral.integral_pos hβ2_lt1 hδ_cont hδ_nn ⟨v0, ⟨hv0_ge, hv0.2⟩, hδ_pos⟩
      have hi1 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₁ v) ^ M.n) volume p₂.β 1 :=
        (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₁).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
      have hi2 : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI G₂ v) ^ M.n) volume p₂.β 1 :=
        (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous G₂).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
      have him : IntervalIntegrable (fun v => 1 - (1 + M.F v - extendUnitI Gm v) ^ M.n) volume p₂.β 1 :=
        (continuousOn_const.sub (((continuousOn_const.add hFc).sub (extendUnitI_continuous Gm).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
      dsimp only [δ] at hint_pos
      rw [intervalIntegral.integral_sub him ((hi1.const_mul _).add (hi2.const_mul _)),
          intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_pos
      linarith
    unfold apExogPot
    change _ < (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI Gm v))
      + (∫ v in p₁.β..1, (1 - (extendUnitI Gm v) ^ M.n))
      + (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI Gm v - M.F v))
      + (∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI Gm v) ^ M.n))
    rw [← hL1, ← hL2]
    linarith

/-- Exact lattice modularity of `apExogPot`:
`Φ(max G₁ G₂) + Φ(min G₁ G₂) = Φ(G₁) + Φ(G₂)`. -/
lemma apExogPot_modular (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ)
    (G₁ G₂ : C(UnitI, ℝ)) :
    apExogPot M p₁ p₂ x₁ x₂ (maxC G₁ G₂) + apExogPot M p₁ p₂ x₁ x₂ (minC G₁ G₂) =
      apExogPot M p₁ p₂ x₁ x₂ G₁ + apExogPot M p₁ p₂ x₁ x₂ G₂ := by
  have hpt : ∀ (φ : ℝ → ℝ → ℝ) (v : ℝ),
      φ v (extendUnitI (maxC G₁ G₂) v) + φ v (extendUnitI (minC G₁ G₂) v) =
        φ v (extendUnitI G₁ v) + φ v (extendUnitI G₂ v) := by
    intro φ v
    change φ v (max (extendUnitI G₁ v) (extendUnitI G₂ v)) +
      φ v (min (extendUnitI G₁ v) (extendUnitI G₂ v)) = _
    rcases le_total (extendUnitI G₁ v) (extendUnitI G₂ v) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, add_comm]
    · rw [max_eq_left hle, min_eq_right hle]
  have hint_mod : ∀ (a b : ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ G : C(UnitI, ℝ), IntervalIntegrable (fun v => φ v (extendUnitI G v)) volume a b) →
      (∫ v in a..b, φ v (extendUnitI (maxC G₁ G₂) v)) + (∫ v in a..b, φ v (extendUnitI (minC G₁ G₂) v)) =
        (∫ v in a..b, φ v (extendUnitI G₁ v)) + (∫ v in a..b, φ v (extendUnitI G₂ v)) := by
    intro a b φ hi
    rw [← intervalIntegral.integral_add (hi (maxC G₁ G₂)) (hi (minC G₁ G₂)),
        ← intervalIntegral.integral_add (hi G₁) (hi G₂)]
    exact intervalIntegral.integral_congr fun v _ => hpt φ v
  have hm1 := hint_mod p₁.r p₁.β (fun _ y => 1 - y) fun G =>
    (continuousOn_const.sub (extendUnitI_continuous G).continuousOn).intervalIntegrable_of_Icc p₁.hrβ
  have hm2 := hint_mod p₁.β 1 (fun _ y => 1 - y ^ M.n) fun G =>
    (continuousOn_const.sub ((extendUnitI_continuous G).continuousOn.pow M.n)).intervalIntegrable_of_Icc p₁.hβ1
  have hFc2a : ContinuousOn M.F (Icc p₂.r p₂.β) :=
    M.F_continuousOn_Iic.mono (fun v (hv : v ∈ Icc p₂.r p₂.β) => hv.2.trans p₂.hβ1)
  have hm3 := hint_mod p₂.r p₂.β (fun v y => y - M.F v) fun G =>
    ((extendUnitI_continuous G).continuousOn.sub hFc2a).intervalIntegrable_of_Icc p₂.hrβ
  have hFc2b : ContinuousOn M.F (Icc p₂.β 1) := M.F_continuousOn_Iic.mono Icc_subset_Iic_self
  have hm4 := hint_mod p₂.β 1 (fun v y => 1 - (1 + M.F v - y) ^ M.n) fun G =>
    (continuousOn_const.sub (((continuousOn_const.add hFc2b).sub (extendUnitI_continuous G).continuousOn).pow M.n)).intervalIntegrable_of_Icc p₂.hβ1
  unfold apExogPot
  have ha1 : (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI (maxC G₁ G₂) v)) +
      (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI (minC G₁ G₂) v)) =
      (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₁ v)) +
      (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - extendUnitI G₂ v)) := by
    rw [← mul_add, ← mul_add, hm1]
  have ha3 : (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI (maxC G₁ G₂) v - M.F v)) +
      (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI (minC G₁ G₂) v - M.F v)) =
      (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI G₁ v - M.F v)) +
      (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (extendUnitI G₂ v - M.F v)) := by
    rw [← mul_add, ← mul_add, hm3]
  linarith

/-- Maximizer set of `apExogPot M p₁ p₂ x₁ x₂` over `EffDistSet M`. -/
def APMaxSet (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ) : Set C(UnitI, ℝ) :=
  {G ∈ EffDistSet M | ∀ H ∈ EffDistSet M, apExogPot M p₁ p₂ x₁ x₂ H ≤ apExogPot M p₁ p₂ x₁ x₂ G}

/-- Seller 2's pool winning probability induced by `G = F₀`. -/
noncomputable def rivalPoolProb (M : Market) (p₂ : APParam) (G : C(UnitI, ℝ)) : ℝ :=
  poolAvg M.n (1 + M.F p₂.r - extendUnitI G p₂.r) (1 + M.F p₂.β - extendUnitI G p₂.β)

/-- Seller 1's pool winning probability induced by `G = F₀`. -/
noncomputable def ownPoolProb (M : Market) (p₁ : APParam) (G : C(UnitI, ℝ)) : ℝ :=
  poolAvg M.n (extendUnitI G p₁.r) (extendUnitI G p₁.β)

lemma continuous_poolAvg (n : ℕ) (hn : 1 ≤ n) : Continuous (fun p : ℝ × ℝ => poolAvg n p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => poolAvg n p.1 p.2) =
      (fun p : ℝ × ℝ => (∑ k ∈ Finset.range n, p.1 ^ k * p.2 ^ (n - 1 - k)) / (n : ℝ)) := by
    ext p; exact poolAvg_eq_sum n hn p.1 p.2
  rw [heq]
  fun_prop

lemma continuous_extendUnitI_eval (v : ℝ) : Continuous (fun G : C(UnitI, ℝ) => extendUnitI G v) := by
  rw [Metric.continuous_iff]
  intro G ε hε
  refine ⟨ε, hε, fun G' hdist => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (extendUnitI_dist_le G' G v) hdist

lemma continuous_ownPoolProb (M : Market) (p₁ : APParam) : Continuous (ownPoolProb M p₁) :=
  (continuous_poolAvg M.n (by have := M.hn; omega)).comp
    ((continuous_extendUnitI_eval p₁.r).prodMk (continuous_extendUnitI_eval p₁.β))

lemma continuous_rivalPoolProb (M : Market) (p₂ : APParam) : Continuous (rivalPoolProb M p₂) :=
  (continuous_poolAvg M.n (by have := M.hn; omega)).comp
    ((continuous_const.sub (continuous_extendUnitI_eval p₂.r)).prodMk
     (continuous_const.sub (continuous_extendUnitI_eval p₂.β)))

lemma ownPoolProb_mem_Icc {M : Market} {p₁ : APParam} {G : C(UnitI, ℝ)} (hG : G ∈ EffDistSet M) :
    ownPoolProb M p₁ G ∈ Icc (0 : ℝ) 1 := by
  have hr := extendUnitI_mem_Icc hG ⟨p₁.hr0, p₁.hr1⟩
  have hβ := extendUnitI_mem_Icc hG ⟨p₁.hβ0, p₁.hβ1⟩
  have hFr := (M.F_mem_Icc_Iic p₁.hr1).1
  have hFβ := (M.F_mem_Icc_Iic p₁.hβ1).1
  exact ⟨poolAvg_nonneg M.hn (hFr.trans hr.1) (hFβ.trans hβ.1),
         poolAvg_le_one M.hn (hFr.trans hr.1) hr.2 (hFβ.trans hβ.1) hβ.2⟩

lemma rivalPoolProb_mem_Icc {M : Market} {p₂ : APParam} {G : C(UnitI, ℝ)} (hG : G ∈ EffDistSet M) :
    rivalPoolProb M p₂ G ∈ Icc (0 : ℝ) 1 := by
  have hr := extendUnitI_mem_Icc hG ⟨p₂.hr0, p₂.hr1⟩
  have hβ := extendUnitI_mem_Icc hG ⟨p₂.hβ0, p₂.hβ1⟩
  have hFr := M.F_mem_Icc_Iic p₂.hr1
  have hFβ := M.F_mem_Icc_Iic p₂.hβ1
  exact ⟨poolAvg_nonneg M.hn (by linarith [hr.2, hFr.1]) (by linarith [hβ.2, hFβ.1]),
         poolAvg_le_one M.hn (by linarith [hr.2, hFr.1]) (by linarith [hr.1])
           (by linarith [hβ.2, hFβ.1]) (by linarith [hβ.1])⟩

lemma continuous_apExogPot_G (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ) :
    Continuous (apExogPot M p₁ p₂ x₁ x₂) := by
  rw [Metric.continuous_iff]
  intro G ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp (continuous_apExogPot M p₁ p₂) ((x₁, x₂), G) ε hε
  refine ⟨δ, hδ, fun G' hG' => hcont ((x₁, x₂), G') ?_⟩
  exact max_lt (by simpa using hδ) hG'

lemma tendsto_apExogPot (M : Market) (p₁ p₂ : APParam) {ι : Type*} {l : Filter ι}
    {x₁s x₂s : ι → ℝ} {Gs : ι → C(UnitI, ℝ)} {x₁ x₂ : ℝ} {G : C(UnitI, ℝ)}
    (h1 : Tendsto x₁s l (𝓝 x₁)) (h2 : Tendsto x₂s l (𝓝 x₂)) (hG : Tendsto Gs l (𝓝 G)) :
    Tendsto (fun i => apExogPot M p₁ p₂ (x₁s i) (x₂s i) (Gs i)) l
      (𝓝 (apExogPot M p₁ p₂ x₁ x₂ G)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp (continuous_apExogPot M p₁ p₂) ((x₁, x₂), G) ε hε
  have h1' : ∀ᶠ i in l, dist (x₁s i) x₁ < δ := Metric.tendsto_nhds.mp h1 δ hδ
  have h2' : ∀ᶠ i in l, dist (x₂s i) x₂ < δ := Metric.tendsto_nhds.mp h2 δ hδ
  have hG' : ∀ᶠ i in l, dist (Gs i) G < δ := Metric.tendsto_nhds.mp hG δ hδ
  filter_upwards [h1', h2', hG'] with i hi1 hi2 hiG
  exact hcont ((x₁s i, x₂s i), Gs i) (max_lt (max_lt hi1 hi2) hiG)

lemma apMaxSet_nonempty (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ) :
    (APMaxSet M p₁ p₂ x₁ x₂).Nonempty := by
  have hne : (EffDistSet M).Nonempty := ⟨effDistToC M (uniformVisit M) 0, effDistToC_mem M _ 0⟩
  obtain ⟨G, hG, hmax⟩ := (isCompact_effDistSet M).exists_isMaxOn hne
    (continuous_apExogPot_G M p₁ p₂ x₁ x₂).continuousOn
  exact ⟨G, hG, fun H hH => hmax hH⟩

lemma apMaxSet_convex (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ) :
    Convex ℝ (APMaxSet M p₁ p₂ x₁ x₂) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab
  refine ⟨effDistSet_convex M hG₁.1 hG₂.1 ha hb hab, fun H hH => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hconc := apExogPot_concave M p₁ p₂ x₁ x₂ hG₁.1 hG₂.1 hb (by linarith)
  have h1 := hG₁.2 H hH
  have h2 := hG₂.2 H hH
  nlinarith

/-- All maximizers in `APMaxSet M p₁ p₂ x₁ x₂` agree identically on `[min p₁.β p₂.β, 1]`. -/
lemma apMaxSet_eq_on_top (M : Market) (p₁ p₂ : APParam) (x₁ x₂ : ℝ)
    {G₁ G₂ : C(UnitI, ℝ)} (hG₁ : G₁ ∈ APMaxSet M p₁ p₂ x₁ x₂) (hG₂ : G₂ ∈ APMaxSet M p₁ p₂ x₁ x₂) :
    ∀ v ∈ Icc (min p₁.β p₂.β) 1, extendUnitI G₁ v = extendUnitI G₂ v := by
  by_contra hne
  push Not at hne
  have hstrict := apExogPot_strict_midpoint M p₁ p₂ x₁ x₂ hG₁.1 hG₂.1 hne
  have hmid_mem : (1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂ ∈ EffDistSet M :=
    effDistSet_convex M hG₁.1 hG₂.1 (by norm_num) (by norm_num) (by norm_num)
  have h1 := hG₁.2 _ hmid_mem
  have h2 := hG₂.2 _ hmid_mem
  linarith

/-- Topkis monotonicity in `x₂`: increasing `x₂` weakly raises `G` everywhere on `[p₂.r, p₂.β]`,
and hence weakly lowers `rivalPoolProb M p₂ G`. -/
lemma apMaxSet_topkis_x2 (M : Market) (p₁ p₂ : APParam) (x₁ : ℝ)
    {x₂ x₂' : ℝ} (hlt : x₂ < x₂') (hrβ : p₂.r < p₂.β)
    {G G' : C(UnitI, ℝ)} (hG : G ∈ APMaxSet M p₁ p₂ x₁ x₂) (hG' : G' ∈ APMaxSet M p₁ p₂ x₁ x₂') :
    (∀ v ∈ Icc p₂.r p₂.β, extendUnitI G v ≤ extendUnitI G' v) ∧
      rivalPoolProb M p₂ G' ≤ rivalPoolProb M p₂ G := by
  let Gmax := maxC G G'
  let Gmin := minC G G'
  have hmax_mem : Gmax ∈ EffDistSet M := effDistSet_maxC hG.1 hG'.1
  have hmin_mem : Gmin ∈ EffDistSet M := effDistSet_minC hG.1 hG'.1
  have hopt1 := hG.2 Gmin hmin_mem
  have hopt2 := hG'.2 Gmax hmax_mem
  have hmod := apExogPot_modular M p₁ p₂ x₁ x₂ G G'
  have hdiff_pot : ∀ H : C(UnitI, ℝ),
      apExogPot M p₁ p₂ x₁ x₂' H - apExogPot M p₁ p₂ x₁ x₂ H =
        (M.n : ℝ) * (x₂' - x₂) * ∫ v in p₂.r..p₂.β, (extendUnitI H v - M.F v) := by
    intro H; unfold apExogPot; ring
  have hint_nonneg : 0 ≤ (M.n : ℝ) * (x₂' - x₂) *
      ∫ v in p₂.r..p₂.β, (extendUnitI G' v - extendUnitI Gmax v) := by
    have hFc : ContinuousOn M.F (Icc p₂.r p₂.β) :=
      M.F_continuousOn_Iic.mono (fun v (hv : v ∈ Icc p₂.r p₂.β) => hv.2.trans p₂.hβ1)
    have hi1 : IntervalIntegrable (fun v => extendUnitI G' v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous G').continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    have hi2 : IntervalIntegrable (fun v => extendUnitI Gmax v - M.F v) volume p₂.r p₂.β :=
      ((extendUnitI_continuous Gmax).continuousOn.sub hFc).intervalIntegrable_of_Icc p₂.hrβ
    have hsub : (∫ v in p₂.r..p₂.β, (extendUnitI G' v - M.F v)) -
        (∫ v in p₂.r..p₂.β, (extendUnitI Gmax v - M.F v)) =
        ∫ v in p₂.r..p₂.β, (extendUnitI G' v - extendUnitI Gmax v) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun v _ => by ring
    have hd1 := hdiff_pot G'
    have hd2 := hdiff_pot Gmax
    have hmul := mul_sub ((M.n : ℝ) * (x₂' - x₂))
      (∫ v in p₂.r..p₂.β, (extendUnitI G' v - M.F v))
      (∫ v in p₂.r..p₂.β, (extendUnitI Gmax v - M.F v))
    rw [hsub] at hmul
    change apExogPot M p₁ p₂ x₁ x₂ Gmax + apExogPot M p₁ p₂ x₁ x₂ Gmin = _ at hmod
    linarith
  have hle_pt : ∀ v ∈ Icc p₂.r p₂.β, extendUnitI G v ≤ extendUnitI G' v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v0, hv0, hgt⟩ := hnot
    have hcont : ContinuousOn (fun v => extendUnitI Gmax v - extendUnitI G' v) (Icc p₂.r p₂.β) :=
      (extendUnitI_continuous Gmax).continuousOn.sub (extendUnitI_continuous G').continuousOn
    have hnn : ∀ v ∈ Ioc p₂.r p₂.β, 0 ≤ extendUnitI Gmax v - extendUnitI G' v := fun v _ => by
      change 0 ≤ max (extendUnitI G v) (extendUnitI G' v) - extendUnitI G' v
      linarith [le_max_right (extendUnitI G v) (extendUnitI G' v)]
    have hpos0 : 0 < extendUnitI Gmax v0 - extendUnitI G' v0 := by
      change 0 < max (extendUnitI G v0) (extendUnitI G' v0) - extendUnitI G' v0
      rw [max_eq_left hgt.le]; linarith
    have hint_pos := intervalIntegral.integral_pos hrβ hcont hnn ⟨v0, hv0, hpos0⟩
    have hneg : ∫ v in p₂.r..p₂.β, (extendUnitI G' v - extendUnitI Gmax v) =
        -(∫ v in p₂.r..p₂.β, (extendUnitI Gmax v - extendUnitI G' v)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext v; ring
    rw [hneg] at hint_nonneg
    nlinarith [mul_pos M.n_pos_real (sub_pos.mpr hlt)]
  refine ⟨hle_pt, ?_⟩
  unfold rivalPoolProb
  have hr_le := hle_pt p₂.r (left_mem_Icc.mpr p₂.hrβ)
  have hβ_le := hle_pt p₂.β (right_mem_Icc.mpr p₂.hrβ)
  have hnn1 : 0 ≤ 1 + M.F p₂.r - extendUnitI G' p₂.r := by
    linarith [(M.F_mem_Icc_Iic p₂.hr1).1, (extendUnitI_mem_Icc hG'.1 ⟨p₂.hr0, p₂.hr1⟩).2]
  have hnn2 : 0 ≤ 1 + M.F p₂.β - extendUnitI G' p₂.β := by
    linarith [(M.F_mem_Icc_Iic p₂.hβ1).1, (extendUnitI_mem_Icc hG'.1 ⟨p₂.hβ0, p₂.hβ1⟩).2]
  by_cases hstrict : 1 + M.F p₂.r - extendUnitI G' p₂.r < 1 + M.F p₂.r - extendUnitI G p₂.r ∨
      1 + M.F p₂.β - extendUnitI G' p₂.β < 1 + M.F p₂.β - extendUnitI G p₂.β
  · exact (poolAvg_diff_pos M.hn hnn1 hnn2 (by linarith) (by linarith) hstrict).le
  · push Not at hstrict
    have hr_eq : extendUnitI G' p₂.r = extendUnitI G p₂.r := by linarith
    have hβ_eq : extendUnitI G' p₂.β = extendUnitI G p₂.β := by linarith
    rw [hr_eq, hβ_eq]

/-- Inner fixed point: for every `x₁ ∈ [0, 1]`, there exists a UNIQUE `x₂ ∈ [0, 1]` such that
some `G ∈ APMaxSet M p₁ p₂ x₁ x₂` satisfies `rivalPoolProb M p₂ G = x₂`, and the set of such
`G` is convex. -/
lemma apExog_inner_fixed_point (M : Market) (p₁ p₂ : APParam) (x₁ : ℝ) :
    ∃! x₂ : ℝ, x₂ ∈ Icc (0 : ℝ) 1 ∧
      ∃ G ∈ APMaxSet M p₁ p₂ x₁ x₂, rivalPoolProb M p₂ G = x₂ := by
  by_cases hrβ : p₂.r = p₂.β
  · -- Degenerate pool: `apExogPot` is independent of `x₂`, and `rivalPoolProb = (1 + F(β) - G(β))^(n-1)` is constant!
    obtain ⟨G0, hG0⟩ := apMaxSet_nonempty M p₁ p₂ x₁ 0
    have hindep : ∀ x₂ x₂' G, apExogPot M p₁ p₂ x₁ x₂ G = apExogPot M p₁ p₂ x₁ x₂' G := by
      intro x₂ x₂' G; unfold apExogPot; rw [hrβ, intervalIntegral.integral_same]; ring
    refine ⟨rivalPoolProb M p₂ G0, ⟨rivalPoolProb_mem_Icc hG0.1, G0,
      ⟨hG0.1, fun H hH => by rw [hindep _ 0 H, hindep _ 0 G0]; exact hG0.2 H hH⟩, rfl⟩, ?_⟩
    rintro x₂ ⟨_, G, hG, hGx⟩
    have hG0' : G0 ∈ APMaxSet M p₁ p₂ x₁ x₂ :=
      ⟨hG0.1, fun H hH => by rw [hindep _ 0 H, hindep _ 0 G0]; exact hG0.2 H hH⟩
    have heqβ := apMaxSet_eq_on_top M p₁ p₂ x₁ x₂ hG hG0' p₂.β ⟨min_le_right _ _, p₂.hβ1⟩
    rw [← hGx]; unfold rivalPoolProb; rw [hrβ, heqβ]
  · have hlt : p₂.r < p₂.β := lt_of_le_of_ne p₂.hrβ hrβ
    -- Uniqueness by Topkis monotonicity
    have huniq : ∀ x₂ x₂', (∃ G ∈ APMaxSet M p₁ p₂ x₁ x₂, rivalPoolProb M p₂ G = x₂) →
        (∃ G' ∈ APMaxSet M p₁ p₂ x₁ x₂', rivalPoolProb M p₂ G' = x₂') → x₂ = x₂' := by
      intro x₂ x₂' ⟨G, hG, hGx⟩ ⟨G', hG', hG'x⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle := (apMaxSet_topkis_x2 M p₁ p₂ x₁ h12 hlt hG hG').2
        linarith
      · have hle := (apMaxSet_topkis_x2 M p₁ p₂ x₁ h21 hlt hG' hG).2
        linarith
    -- Existence via `sSup {x ∈ [0, 1] | ∃ G ∈ MaxSet x, x ≤ rivalPoolProb G}` + compactness + IVT
    let E : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ∃ G ∈ APMaxSet M p₁ p₂ x₁ x, x ≤ rivalPoolProb M p₂ G}
    have h0E : (0 : ℝ) ∈ E := by
      obtain ⟨G0, hG0⟩ := apMaxSet_nonempty M p₁ p₂ x₁ 0
      exact ⟨left_mem_Icc.mpr zero_le_one, G0, hG0, (rivalPoolProb_mem_Icc hG0.1).1⟩
    have hE_bdd : BddAbove E := ⟨1, fun _ hx => hx.1.2⟩
    let xstar := sSup E
    have hxstar_mem : xstar ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hE_bdd h0E, csSup_le ⟨0, h0E⟩ fun _ hx => hx.1.2⟩
    -- Helper: closedness of upper/lower witness sets via compactness of `EffDistSet M`
    have hex_ge : ∃ G_ ∈ APMaxSet M p₁ p₂ x₁ xstar, xstar ≤ rivalPoolProb M p₂ G_ := by
      have hcl : xstar ∈ closure E := csSup_mem_closure ⟨0, h0E⟩ hE_bdd
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨xn, hxnE, hxn_lim⟩ := hcl
      choose Gn hGn_max hGn_ge using fun k => (hxnE k).2
      obtain ⟨G_, hG_mem, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_effDistSet M).isSeqCompact (fun k => (hGn_max k).1)
      have hG_max : G_ ∈ APMaxSet M p₁ p₂ x₁ xstar := by
        refine ⟨hG_mem, fun H hH => ?_⟩
        have hLHS := tendsto_apExogPot M p₁ p₂ (tendsto_const_nhds (x := x₁))
          (hxn_lim.comp hφ_mono.tendsto_atTop) (tendsto_const_nhds (x := H))
        have hRHS := tendsto_apExogPot M p₁ p₂ (tendsto_const_nhds (x := x₁))
          (hxn_lim.comp hφ_mono.tendsto_atTop) hφ_lim
        exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => (hGn_max (φ k)).2 H hH)
      have hge : xstar ≤ rivalPoolProb M p₂ G_ :=
        le_of_tendsto_of_tendsto (hxn_lim.comp hφ_mono.tendsto_atTop)
          ((continuous_rivalPoolProb M p₂).continuousAt.tendsto.comp hφ_lim)
          (Filter.Eventually.of_forall fun k => hGn_ge (φ k))
      exact ⟨G_, hG_max, hge⟩
    have hex_le : ∃ Gp ∈ APMaxSet M p₁ p₂ x₁ xstar, rivalPoolProb M p₂ Gp ≤ xstar := by
      rcases eq_or_lt_of_le hxstar_mem.2 with hx1 | hxlt1
      · obtain ⟨G_, hG_, _⟩ := hex_ge
        exact ⟨G_, hG_, by rw [hx1]; exact (rivalPoolProb_mem_Icc hG_.1).2⟩
      · let yn : ℕ → ℝ := fun k => min 1 (xstar + (1 - xstar) / ((k : ℝ) + 2))
        have hyn_gt : ∀ k, xstar < yn k := fun k => lt_min hxlt1 (by
          have : 0 < (1 - xstar) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hxlt1) (by positivity)
          linarith)
        have hyn_mem : ∀ k, yn k ∈ Icc (0 : ℝ) 1 := fun k =>
          ⟨hxstar_mem.1.trans (hyn_gt k).le, min_le_left _ _⟩
        have hyn_lim : Tendsto yn atTop (𝓝 xstar) := by
          have h1 : Tendsto (fun k : ℕ => xstar + (1 - xstar) / ((k : ℝ) + 2)) atTop (𝓝 (xstar + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h1
          have h2 : Tendsto yn atTop (𝓝 (min 1 xstar)) := tendsto_const_nhds.min h1
          rwa [min_eq_right hxstar_mem.2] at h2
        choose Gn hGn_max using fun k => apMaxSet_nonempty M p₁ p₂ x₁ (yn k)
        have hGn_lt : ∀ k, rivalPoolProb M p₂ (Gn k) < yn k := by
          intro k
          by_contra hge; push Not at hge
          have hkE : yn k ∈ E := ⟨hyn_mem k, Gn k, hGn_max k, hge⟩
          exact not_le.mpr (hyn_gt k) (le_csSup hE_bdd hkE)
        obtain ⟨Gp, hGp_mem, φ, hφ_mono, hφ_lim⟩ :=
          (isCompact_effDistSet M).isSeqCompact (fun k => (hGn_max k).1)
        have hGp_max : Gp ∈ APMaxSet M p₁ p₂ x₁ xstar := by
          refine ⟨hGp_mem, fun H hH => ?_⟩
          have hLHS := tendsto_apExogPot M p₁ p₂ (tendsto_const_nhds (x := x₁))
            (hyn_lim.comp hφ_mono.tendsto_atTop) (tendsto_const_nhds (x := H))
          have hRHS := tendsto_apExogPot M p₁ p₂ (tendsto_const_nhds (x := x₁))
            (hyn_lim.comp hφ_mono.tendsto_atTop) hφ_lim
          exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => (hGn_max (φ k)).2 H hH)
        have hle : rivalPoolProb M p₂ Gp ≤ xstar :=
          le_of_tendsto_of_tendsto ((continuous_rivalPoolProb M p₂).continuousAt.tendsto.comp hφ_lim)
            (hyn_lim.comp hφ_mono.tendsto_atTop)
            (Filter.Eventually.of_forall fun k => (hGn_lt (φ k)).le)
        exact ⟨Gp, hGp_max, hle⟩
    obtain ⟨G_, hG_, hge⟩ := hex_ge
    obtain ⟨Gp, hGp, hle⟩ := hex_le
    -- Apply 1D IVT along convex segment `(1 - t) • Gp + t • G_` inside `APMaxSet`
    let seg : ℝ → C(UnitI, ℝ) := fun t => (1 - t) • Gp + t • G_
    have hseg_cont : Continuous (fun t => rivalPoolProb M p₂ (seg t)) := by
      have hc1 : Continuous (fun t : ℝ => (1 - t) • Gp) :=
        (continuous_const.sub continuous_id).smul continuous_const
      have hc2 : Continuous (fun t : ℝ => t • G_) :=
        continuous_id.smul continuous_const
      exact (continuous_rivalPoolProb M p₂).comp (hc1.add hc2)
    have h0_eq : rivalPoolProb M p₂ (seg 0) = rivalPoolProb M p₂ Gp := by simp [seg]
    have h1_eq : rivalPoolProb M p₂ (seg 1) = rivalPoolProb M p₂ G_ := by simp [seg]
    have hx_mem_seg : xstar ∈ Icc (rivalPoolProb M p₂ (seg 0)) (rivalPoolProb M p₂ (seg 1)) :=
      ⟨by rw [h0_eq]; exact hle, by rw [h1_eq]; exact hge⟩
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hseg_cont.continuousOn hx_mem_seg
    have hGt_max : seg t ∈ APMaxSet M p₁ p₂ x₁ xstar :=
      apMaxSet_convex M p₁ p₂ x₁ xstar hGp hG_ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact ⟨xstar, ⟨hxstar_mem, seg t, hGt_max, hteq⟩,
      fun y ⟨_, Gy, hGy, hGyx⟩ => huniq y xstar ⟨Gy, hGy, hGyx⟩ ⟨seg t, hGt_max, hteq⟩⟩

/-- Simultaneous fixed point `(x₁*, x₂*, G*)`: `G*` maximizes `apExogPot M p₁ p₂ x₁* x₂*`
AND reproduces BOTH pool winning probabilities `x₁* = ownPoolProb` and `x₂* = rivalPoolProb`. -/
lemma apExog_simultaneous_fixed_point (M : Market) (p₁ p₂ : APParam) :
    ∃ (x₁ x₂ : ℝ) (G : C(UnitI, ℝ)),
      x₁ ∈ Icc (0 : ℝ) 1 ∧ x₂ ∈ Icc (0 : ℝ) 1 ∧
      G ∈ APMaxSet M p₁ p₂ x₁ x₂ ∧
      ownPoolProb M p₁ G = x₁ ∧ rivalPoolProb M p₂ G = x₂ := by
  let K_le : Set ℝ := {x₁ ∈ Icc (0 : ℝ) 1 | ∃ x₂ ∈ Icc (0 : ℝ) 1,
    ∃ G ∈ APMaxSet M p₁ p₂ x₁ x₂, rivalPoolProb M p₂ G = x₂ ∧ x₁ ≤ ownPoolProb M p₁ G}
  let K_ge : Set ℝ := {x₁ ∈ Icc (0 : ℝ) 1 | ∃ x₂ ∈ Icc (0 : ℝ) 1,
    ∃ G ∈ APMaxSet M p₁ p₂ x₁ x₂, rivalPoolProb M p₂ G = x₂ ∧ ownPoolProb M p₁ G ≤ x₁}
  have hK_le_closed : IsClosed K_le := by
    rw [← isSeqClosed_iff_isClosed]
    intro xn x₁ hxn hx_lim
    have hx₁_mem : x₁ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun k => (hxn k).1)
    choose yn hyn_mem Gn hGn_max hGn_x2 hGn_le using fun k => (hxn k).2
    obtain ⟨⟨x₂, G⟩, ⟨hx₂_mem, hG_mem⟩, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_Icc.prod (isCompact_effDistSet M)).isSeqCompact (x := fun k => (yn k, Gn k))
        (fun k => ⟨hyn_mem k, (hGn_max k).1⟩)
    have hx2_lim : Tendsto (fun k => yn (φ k)) atTop (𝓝 x₂) := (continuous_fst.tendsto _).comp hφ_lim
    have hG_lim : Tendsto (fun k => Gn (φ k)) atTop (𝓝 G) := (continuous_snd.tendsto _).comp hφ_lim
    have hG_max : G ∈ APMaxSet M p₁ p₂ x₁ x₂ := by
      refine ⟨hG_mem, fun H hH => ?_⟩
      have hLHS := tendsto_apExogPot M p₁ p₂ (hx_lim.comp hφ_mono.tendsto_atTop) hx2_lim (tendsto_const_nhds (x := H))
      have hRHS := tendsto_apExogPot M p₁ p₂ (hx_lim.comp hφ_mono.tendsto_atTop) hx2_lim hG_lim
      exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => (hGn_max (φ k)).2 H hH)
    have hG_x2 : rivalPoolProb M p₂ G = x₂ :=
      tendsto_nhds_unique ((continuous_rivalPoolProb M p₂).continuousAt.tendsto.comp hG_lim)
        (hx2_lim.congr fun k => (hGn_x2 (φ k)).symm)
    have hG_le : x₁ ≤ ownPoolProb M p₁ G :=
      le_of_tendsto_of_tendsto (hx_lim.comp hφ_mono.tendsto_atTop)
        ((continuous_ownPoolProb M p₁).continuousAt.tendsto.comp hG_lim)
        (Filter.Eventually.of_forall fun k => hGn_le (φ k))
    exact ⟨hx₁_mem, x₂, hx₂_mem, G, hG_max, hG_x2, hG_le⟩
  have hK_ge_closed : IsClosed K_ge := by
    rw [← isSeqClosed_iff_isClosed]
    intro xn x₁ hxn hx_lim
    have hx₁_mem : x₁ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun k => (hxn k).1)
    choose yn hyn_mem Gn hGn_max hGn_x2 hGn_ge using fun k => (hxn k).2
    obtain ⟨⟨x₂, G⟩, ⟨hx₂_mem, hG_mem⟩, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_Icc.prod (isCompact_effDistSet M)).isSeqCompact (x := fun k => (yn k, Gn k))
        (fun k => ⟨hyn_mem k, (hGn_max k).1⟩)
    have hx2_lim : Tendsto (fun k => yn (φ k)) atTop (𝓝 x₂) := (continuous_fst.tendsto _).comp hφ_lim
    have hG_lim : Tendsto (fun k => Gn (φ k)) atTop (𝓝 G) := (continuous_snd.tendsto _).comp hφ_lim
    have hG_max : G ∈ APMaxSet M p₁ p₂ x₁ x₂ := by
      refine ⟨hG_mem, fun H hH => ?_⟩
      have hLHS := tendsto_apExogPot M p₁ p₂ (hx_lim.comp hφ_mono.tendsto_atTop) hx2_lim (tendsto_const_nhds (x := H))
      have hRHS := tendsto_apExogPot M p₁ p₂ (hx_lim.comp hφ_mono.tendsto_atTop) hx2_lim hG_lim
      exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => (hGn_max (φ k)).2 H hH)
    have hG_x2 : rivalPoolProb M p₂ G = x₂ :=
      tendsto_nhds_unique ((continuous_rivalPoolProb M p₂).continuousAt.tendsto.comp hG_lim)
        (hx2_lim.congr fun k => (hGn_x2 (φ k)).symm)
    have hG_ge : ownPoolProb M p₁ G ≤ x₁ :=
      le_of_tendsto_of_tendsto ((continuous_ownPoolProb M p₁).continuousAt.tendsto.comp hG_lim)
        (hx_lim.comp hφ_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun k => hGn_ge (φ k))
    exact ⟨hx₁_mem, x₂, hx₂_mem, G, hG_max, hG_x2, hG_ge⟩
  have hcover : Icc (0 : ℝ) 1 ⊆ K_le ∪ K_ge := by
    intro x₁ hx₁
    obtain ⟨x₂, ⟨hx₂, G, hG, hGx2⟩, _⟩ := apExog_inner_fixed_point M p₁ p₂ x₁
    rcases le_total x₁ (ownPoolProb M p₁ G) with hle | hge
    · exact Or.inl ⟨hx₁, x₂, hx₂, G, hG, hGx2, hle⟩
    · exact Or.inr ⟨hx₁, x₂, hx₂, G, hG, hGx2, hge⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ K_le := by
    obtain ⟨x₂, ⟨hx₂, G, hG, hGx2⟩, _⟩ := apExog_inner_fixed_point M p₁ p₂ 0
    exact ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one, x₂, hx₂, G, hG, hGx2,
      (ownPoolProb_mem_Icc hG.1).1⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ K_ge := by
    obtain ⟨x₂, ⟨hx₂, G, hG, hGx2⟩, _⟩ := apExog_inner_fixed_point M p₁ p₂ 1
    exact ⟨right_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one, x₂, hx₂, G, hG, hGx2,
      (ownPoolProb_mem_Icc hG.1).2⟩
  -- Connectedness of `Icc 0 1` yields `x₁* ∈ K_le ∩ K_ge`
  have hnonempty_inter : (Icc (0 : ℝ) 1 ∩ (K_le ∩ K_ge)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcover_open : Icc (0 : ℝ) 1 ⊆ K_leᶜ ∪ K_geᶜ := by
      intro x hx
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      have hin : x ∈ Icc (0 : ℝ) 1 ∩ (K_le ∩ K_ge) := ⟨hx, hnot⟩
      rw [hempty] at hin; exact hin
    have h0V : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ K_geᶜ := by
      refine ⟨left_mem_Icc.mpr zero_le_one, fun h0ge => ?_⟩
      have hin : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ (K_le ∩ K_ge) := ⟨left_mem_Icc.mpr zero_le_one, h0_mem.2, h0ge⟩
      rw [hempty] at hin; exact hin
    have h1U : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ K_leᶜ := by
      refine ⟨right_mem_Icc.mpr zero_le_one, fun h1le => ?_⟩
      have hin : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ (K_le ∩ K_ge) := ⟨right_mem_Icc.mpr zero_le_one, h1le, h1_mem.2⟩
      rw [hempty] at hin; exact hin
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_Icc K_leᶜ K_geᶜ
      hK_le_closed.isOpen_compl hK_ge_closed.isOpen_compl hcover_open ⟨1, h1U⟩ ⟨0, h0V⟩
    rcases hcover hz with hkle | hkge
    · exact hz1 hkle
    · exact hz2 hkge
  obtain ⟨x₁, hx₁, ⟨_, x₂a, hx₂a, Ga, hGa, hGax2, hGale⟩, ⟨_, x₂b, hx₂b, Gb, hGb, hGbx2, hGbge⟩⟩ := hnonempty_inter
  -- By uniqueness of `x₂*(x₁)`, `x₂a = x₂b`!
  obtain ⟨x₂, _, huniq⟩ := apExog_inner_fixed_point M p₁ p₂ x₁
  have hxa_eq : x₂a = x₂ := huniq x₂a ⟨hx₂a, Ga, hGa, hGax2⟩
  have hxb_eq : x₂b = x₂ := huniq x₂b ⟨hx₂b, Gb, hGb, hGbx2⟩
  have hGa' : Ga ∈ APMaxSet M p₁ p₂ x₁ x₂ := hxa_eq ▸ hGa
  have hGb' : Gb ∈ APMaxSet M p₁ p₂ x₁ x₂ := hxb_eq ▸ hGb
  have hGax2' : rivalPoolProb M p₂ Ga = x₂ := hGax2.trans hxa_eq
  have hGbx2' : rivalPoolProb M p₂ Gb = x₂ := hGbx2.trans hxb_eq
  have hx₂_mem : x₂ ∈ Icc (0 : ℝ) 1 := hxa_eq ▸ hx₂a
  -- Both `Ga` and `Gb` have the EXACT SAME `extendUnitI G p₂.β` and `extendUnitI G p₂.r`!
  have heqβ : extendUnitI Ga p₂.β = extendUnitI Gb p₂.β :=
    apMaxSet_eq_on_top M p₁ p₂ x₁ x₂ hGa' hGb' p₂.β ⟨min_le_right _ _, p₂.hβ1⟩
  have heqr : extendUnitI Ga p₂.r = extendUnitI Gb p₂.r := by
    by_contra hne
    have hF2a_β : 0 ≤ 1 + M.F p₂.β - extendUnitI Ga p₂.β := by
      linarith [(M.F_mem_Icc_Iic p₂.hβ1).1, (extendUnitI_mem_Icc hGa'.1 ⟨p₂.hβ0, p₂.hβ1⟩).2]
    have hF2a_r : 0 ≤ 1 + M.F p₂.r - extendUnitI Ga p₂.r := by
      linarith [(M.F_mem_Icc_Iic p₂.hr1).1, (extendUnitI_mem_Icc hGa'.1 ⟨p₂.hr0, p₂.hr1⟩).2]
    have hF2b_r : 0 ≤ 1 + M.F p₂.r - extendUnitI Gb p₂.r := by
      linarith [(M.F_mem_Icc_Iic p₂.hr1).1, (extendUnitI_mem_Icc hGb'.1 ⟨p₂.hr0, p₂.hr1⟩).2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := poolAvg_strictMono_left M.hn hF2b_r hF2a_β (by linarith : 1 + M.F p₂.r - extendUnitI Gb p₂.r < 1 + M.F p₂.r - extendUnitI Ga p₂.r)
      unfold rivalPoolProb at hGax2' hGbx2'
      rw [← heqβ] at hGbx2'; linarith
    · have hlt' := poolAvg_strictMono_left M.hn hF2a_r hF2a_β (by linarith : 1 + M.F p₂.r - extendUnitI Ga p₂.r < 1 + M.F p₂.r - extendUnitI Gb p₂.r)
      unfold rivalPoolProb at hGax2' hGbx2'
      rw [← heqβ] at hGbx2'; linarith
  -- Apply 1D IVT along convex segment `(1 - t) • Gb + t • Ga`
  let seg : ℝ → C(UnitI, ℝ) := fun t => (1 - t) • Gb + t • Ga
  have hseg_cont : Continuous (fun t => ownPoolProb M p₁ (seg t)) := by
    have hc1 : Continuous (fun t : ℝ => (1 - t) • Gb) := (continuous_const.sub continuous_id).smul continuous_const
    have hc2 : Continuous (fun t : ℝ => t • Ga) := continuous_id.smul continuous_const
    exact (continuous_ownPoolProb M p₁).comp (hc1.add hc2)
  have h0_eq : ownPoolProb M p₁ (seg 0) = ownPoolProb M p₁ Gb := by simp [seg]
  have h1_eq : ownPoolProb M p₁ (seg 1) = ownPoolProb M p₁ Ga := by simp [seg]
  have hx1_mem_seg : x₁ ∈ Icc (ownPoolProb M p₁ (seg 0)) (ownPoolProb M p₁ (seg 1)) :=
    ⟨by rw [h0_eq]; exact hGbge, by rw [h1_eq]; exact hGale⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hseg_cont.continuousOn hx1_mem_seg
  have hGt_max : seg t ∈ APMaxSet M p₁ p₂ x₁ x₂ :=
    apMaxSet_convex M p₁ p₂ x₁ x₂ hGb' hGa' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hGt_x2 : rivalPoolProb M p₂ (seg t) = x₂ := by
    unfold rivalPoolProb
    have hr_t : extendUnitI (seg t) p₂.r = extendUnitI Ga p₂.r := by
      change (1 - t) * extendUnitI Gb p₂.r + t * extendUnitI Ga p₂.r = extendUnitI Ga p₂.r
      rw [← heqr]; ring
    have hβ_t : extendUnitI (seg t) p₂.β = extendUnitI Ga p₂.β := by
      change (1 - t) * extendUnitI Gb p₂.β + t * extendUnitI Ga p₂.β = extendUnitI Ga p₂.β
      rw [← heqβ]; ring
    rw [hr_t, hβ_t]; exact hGax2'
  exact ⟨x₁, x₂, seg t, hx₁, hx₂_mem, hGt_max, hteq, hGt_x2⟩

/-- **Unconditional Existence of SR Continuations for Duopoly Asking Prices**:
For EVERY `M : Market` with `M.m = 2` and EVERY `(p₁, p₂) : APParam × APParam`, there exists
a sequentially rational visit strategy `θ : VisitStrategy M` for `(apMech p₁, apMech p₂)`. -/
theorem exists_duopoly_ap_isSR (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    ∃ θ : VisitStrategy M, IsSR M (duopolyAPProfile M hm p₁ p₂) θ := by
  obtain ⟨x₁, x₂, G, _, _, hG_max, hx₁, hx₂⟩ := apExog_simultaneous_fixed_point M p₁ p₂
  obtain ⟨θ, hθ_eq⟩ := exists_visitStrategy_of_effDist M hm hG_max.1
  refine ⟨θ, ?_⟩
  -- For any `θ' : VisitStrategy M`, `apExogPot` at `θ` is ≥ at `θ.mix θ' ε`, so directional derivative ≤ 0!
  let rVec : Fin M.m → ℝ := fun j => if j = 0 then p₁.β else p₂.β
  have hrVec0 : ∀ j, 0 ≤ rVec j := fun j => by dsimp [rVec]; split_ifs; exact p₁.hβ0; exact p₂.hβ0
  have hrVec1 : ∀ j, rVec j ≤ 1 := fun j => by dsimp [rVec]; split_ifs; exact p₁.hβ1; exact p₂.hβ1
  have hG_eff0 : ∀ v ≤ 1, effDist M θ 0 v = extendUnitI G v := hθ_eq
  have hG_eff1 : ∀ v ≤ 1, effDist M θ (rivalIdx M) v = 1 + M.F v - extendUnitI G v := fun v hv => by
    have hsum := duopoly_effDist_sum M hm θ hv
    rw [hθ_eq v hv] at hsum; linarith
  have hx₁_eq : x₁ = poolAvg M.n (effDist M θ 0 p₁.r) (effDist M θ 0 p₁.β) := by
    rw [hG_eff0 p₁.r p₁.hr1, hG_eff0 p₁.β p₁.hβ1]; exact hx₁.symm
  have hx₂_eq : x₂ = poolAvg M.n (effDist M θ (rivalIdx M) p₂.r) (effDist M θ (rivalIdx M) p₂.β) := by
    rw [hG_eff1 p₂.r p₂.hr1, hG_eff1 p₂.β p₂.hβ1]; exact hx₂.symm
  -- Express `apExogPot` for any `ψ : VisitStrategy M` in terms of `potential M rVec ψ` + linear pool terms
  have hpot_eq : ∀ ψ : VisitStrategy M,
      apExogPot M p₁ p₂ x₁ x₂ (effDistToC M ψ 0) =
        potential M rVec ψ
        + (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (1 - effDist M ψ 0 v))
        + (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (1 - effDist M ψ (rivalIdx M) v)) := by
    intro ψ
    have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin_eq_zero_or_rivalIdx M hm j
    have hpot_sum : potential M rVec ψ =
        (∫ v in p₁.β..1, (1 - (effDist M ψ 0 v) ^ M.n)) +
        (∫ v in p₂.β..1, (1 - (effDist M ψ (rivalIdx M) v) ^ M.n)) := by
      unfold potential
      rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm]
      simp [rVec, rivalIdx_ne_zero M]
    rw [hpot_sum]; unfold apExogPot
    have h0 : ∀ v ∈ Icc (0 : ℝ) 1, extendUnitI (effDistToC M ψ 0) v = effDist M ψ 0 v := fun v hv => by
      rw [extendUnitI_eq hv]; rfl
    have h1 : ∀ v ∈ Icc (0 : ℝ) 1, 1 + M.F v - extendUnitI (effDistToC M ψ 0) v =
        effDist M ψ (rivalIdx M) v := fun v hv => by
      rw [h0 v hv]; linarith [duopoly_effDist_sum M hm ψ hv.2]
    have hi1 : ∫ v in p₁.r..p₁.β, (1 - extendUnitI (effDistToC M ψ 0) v) =
        ∫ v in p₁.r..p₁.β, (1 - effDist M ψ 0 v) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [uIcc_of_le p₁.hrβ] at hv
        rw [h0 v ⟨p₁.hr0.trans hv.1, hv.2.trans p₁.hβ1⟩]
    have hi2 : ∫ v in p₁.β..1, (1 - (extendUnitI (effDistToC M ψ 0) v) ^ M.n) =
        ∫ v in p₁.β..1, (1 - (effDist M ψ 0 v) ^ M.n) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [uIcc_of_le p₁.hβ1] at hv
        rw [h0 v ⟨p₁.hβ0.trans hv.1, hv.2⟩]
    have hi3 : ∫ v in p₂.r..p₂.β, (extendUnitI (effDistToC M ψ 0) v - M.F v) =
        ∫ v in p₂.r..p₂.β, (1 - effDist M ψ (rivalIdx M) v) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [uIcc_of_le p₂.hrβ] at hv
        have := h1 v ⟨p₂.hr0.trans hv.1, hv.2.trans p₂.hβ1⟩
        linarith
    have hi4 : ∫ v in p₂.β..1, (1 - (1 + M.F v - extendUnitI (effDistToC M ψ 0) v) ^ M.n) =
        ∫ v in p₂.β..1, (1 - (effDist M ψ (rivalIdx M) v) ^ M.n) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [uIcc_of_le p₂.hβ1] at hv
        rw [h1 v ⟨p₂.hβ0.trans hv.1, hv.2⟩]
    rw [hi1, hi2, hi3, hi4]; ring
  -- Helper: linear pool Fubini identity
  have hlin_fubini : ∀ (p : APParam) (j : Fin M.m) (θ' : VisitStrategy M),
      ∫ v in p.r..p.β, (effDist M θ j v - effDist M θ' j v) =
        ∫ u in M.a..1, (θ'.θ j u - θ.θ j u) * M.f u *
          ((max u p.r - p.r) - (max u p.β - p.β)) := by
    intro p j θ'
    let dg : ℝ → ℝ := fun u => (θ'.θ j u - θ.θ j u) * M.f u
    have hdg_below : ∀ u < M.a, dg u = 0 := fun u hu => by simp [dg, M.hf_below u hu]
    have hdg_int : ∀ c ≤ 1, IntervalIntegrable dg volume c 1 := fun c hc => by
      have hsub := (θ'.mul_f_intervalIntegrable j hc le_rfl).sub (θ.mul_f_intervalIntegrable j hc le_rfl)
      have heq : (fun u => θ'.θ j u * M.f u - θ.θ j u * M.f u) = dg := by ext u; dsimp [dg]; ring
      rwa [heq] at hsub
    have htail : ∀ v ≤ 1, effDist M θ j v - effDist M θ' j v = ∫ u in v..1, dg u := fun v hv => by
      unfold effDist
      have hsub := intervalIntegral.integral_sub (θ'.mul_f_intervalIntegrable j hv le_rfl)
        (θ.mul_f_intervalIntegrable j hv le_rfl)
      have heq : (fun u => θ'.θ j u * M.f u - θ.θ j u * M.f u) = dg := by ext u; dsimp [dg]; ring
      rw [heq] at hsub; linarith
    have hf1 := fubini_tail_integral M.ha0 M.ha1 p.hr0 p.hr1 (φ := fun _ => (1 : ℝ))
      continuousOn_const (hdg_int (min M.a p.r) ((min_le_right _ _).trans p.hr1)) hdg_below
    have hf2 := fubini_tail_integral M.ha0 M.ha1 p.hβ0 p.hβ1 (φ := fun _ => (1 : ℝ))
      continuousOn_const (hdg_int (min M.a p.β) ((min_le_right _ _).trans p.hβ1)) hdg_below
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hf1 hf2
    have hcongr1 : ∫ v in p.r..1, (effDist M θ j v - effDist M θ' j v) = ∫ v in p.r..1, ∫ u in v..1, dg u :=
      intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le p.hr1] at hv; exact htail v hv.2
    have hcongr2 : ∫ v in p.β..1, (effDist M θ j v - effDist M θ' j v) = ∫ v in p.β..1, ∫ u in v..1, dg u :=
      intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le p.hβ1] at hv; exact htail v hv.2
    have hdiff_cont : ContinuousOn (fun v => effDist M θ j v - effDist M θ' j v) (Iic 1) :=
      (effDist_continuousOn θ j).sub (effDist_continuousOn θ' j)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hdiff_cont.mono (fun v (hv : v ∈ Icc p.r p.β) => hv.2.trans p.hβ1)).intervalIntegrable_of_Icc (μ := volume) p.hrβ)
      ((hdiff_cont.mono Icc_subset_Iic_self).intervalIntegrable_of_Icc (μ := volume) p.hβ1)
    have hi_a1 : IntervalIntegrable (fun u => dg u * (max u p.r - p.r)) volume M.a 1 :=
      (hdg_int M.a M.ha1.le).mul_continuousOn ((continuous_id.max continuous_const).sub continuous_const).continuousOn
    have hi_a2 : IntervalIntegrable (fun u => dg u * (max u p.β - p.β)) volume M.a 1 :=
      (hdg_int M.a M.ha1.le).mul_continuousOn ((continuous_id.max continuous_const).sub continuous_const).continuousOn
    have hsub_int := intervalIntegral.integral_sub hi_a1 hi_a2
    have hfun : (fun u => dg u * (max u p.r - p.r) - dg u * (max u p.β - p.β)) =
        (fun u => dg u * ((max u p.r - p.r) - (max u p.β - p.β))) := by ext u; ring
    rw [hfun] at hsub_int
    linarith
  -- Compute directional derivative ≤ 0 for every `θ' : VisitStrategy M`
  let s : Fin M.m → ℝ → ℝ := fun j v =>
    surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v
  have hs_decomp : ∀ (p : APParam) (j : Fin M.m) (xj : ℝ),
      xj = poolAvg M.n (effDist M θ j p.r) (effDist M θ j p.β) →
      ∀ u ∈ Icc M.a 1,
        surplus M (apMech p) (effDist M θ j) u =
          surplus M (SPA p.β p.hβ0 p.hβ1) (effDist M θ j) u +
            xj * ((max u p.r - p.r) - (max u p.β - p.β)) := by
    intro p j xj hxj u hu
    have hu0 : 0 ≤ u := M.ha0.trans hu.1
    have hmono := vs_effDist_monotoneOn θ j
    have hnn : ∀ v ≤ 1, 0 ≤ effDist M θ j v := fun v hv => effDist_nonneg θ j hv
    rw [surplus_SPA_eq M p.β p.hβ0 p.hβ1 _ hmono hnn hu0 hu.2]
    by_cases hur : u < p.r
    · rw [surplus_zero_of_le_r M (apMech p) _ hu0 (by rw [apMech_r]; exact hur.le),
          max_eq_right hur.le, max_eq_right (hur.le.trans p.hrβ), intervalIntegral.integral_same]
      ring
    · push Not at hur
      by_cases huβ : u ≤ p.β
      · rw [surplus_apMech_in_pool M p _ hmono hnn hur huβ,
            max_eq_left hur, max_eq_right huβ, intervalIntegral.integral_same, hxj]
        ring
      · push Not at huβ
        rw [surplus_apMech_ge_β M p _ hmono hnn huβ.le hu.2,
            max_eq_left hur, max_eq_left huβ.le, hxj]
        ring
  have hdir_le : ∀ θ' : VisitStrategy M,
      (M.n : ℝ) * ∑ j : Fin M.m, ∫ u in M.a..1, (θ'.θ j u - θ.θ j u) * s j u * M.f u ≤ 0 := by
    intro θ'
    have hθ_toC_eq : effDistToC M θ 0 = G := by
      ext ⟨v, hv⟩; change effDist M θ 0 v = G ⟨v, hv⟩
      rw [hθ_eq v hv.2, extendUnitI_eq hv]
    have hmax_θ : ∀ ψ : VisitStrategy M,
        apExogPot M p₁ p₂ x₁ x₂ (effDistToC M ψ 0) ≤ apExogPot M p₁ p₂ x₁ x₂ (effDistToC M θ 0) := by
      intro ψ; rw [hθ_toC_eq]; exact hG_max.2 _ (effDistToC_mem M ψ 0)
    have hlin_mix : ∀ (p : APParam) (j : Fin M.m) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
        (∫ v in p.r..p.β, (1 - effDist M (θ.mix θ' ε hε0 hε1) j v)) -
        (∫ v in p.r..p.β, (1 - effDist M θ j v)) =
          ε * ∫ v in p.r..p.β, (effDist M θ j v - effDist M θ' j v) := by
      intro p j ε hε0 hε1
      have h1 : IntervalIntegrable (fun v => 1 - effDist M (θ.mix θ' ε hε0 hε1) j v) volume p.r p.β :=
        (continuousOn_const.sub ((effDist_continuousOn _ j).mono (fun v (hv : v ∈ Icc p.r p.β) => hv.2.trans p.hβ1))).intervalIntegrable_of_Icc p.hrβ
      have h2 : IntervalIntegrable (fun v => 1 - effDist M θ j v) volume p.r p.β :=
        (continuousOn_const.sub ((effDist_continuousOn _ j).mono (fun v (hv : v ∈ Icc p.r p.β) => hv.2.trans p.hβ1))).intervalIntegrable_of_Icc p.hrβ
      rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro v hv
      rw [uIcc_of_le p.hrβ] at hv
      dsimp only
      rw [effDist_mix θ θ' hε0 hε1 j (hv.2.trans p.hβ1)]; ring
    have hderiv_pot := prop1_potential_deriv M rVec hrVec0 hrVec1 θ θ'
    let Dlin : ℝ := (M.n : ℝ) * x₁ * (∫ v in p₁.r..p₁.β, (effDist M θ 0 v - effDist M θ' 0 v)) +
      (M.n : ℝ) * x₂ * (∫ v in p₂.r..p₂.β, (effDist M θ (rivalIdx M) v - effDist M θ' (rivalIdx M) v))
    have hslope_pot : Tendsto (fun ε : ℝ =>
        (if h : 0 ≤ ε ∧ ε ≤ 1 then (potential M rVec (θ.mix θ' ε h.1 h.2) - potential M rVec θ) / ε else 0))
        (𝓝[Ioc (0 : ℝ) 1] 0)
        (𝓝 ((M.n : ℝ) * ∑ j : Fin M.m,
          ∫ v in M.a..1, (θ'.θ j v - θ.θ j v) *
            surplus M (SPA (rVec j) (hrVec0 j) (hrVec1 j)) (effDist M θ j) v * M.f v)) := by
      have hst := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_pot).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1 \ {0})
          fun x hx => ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩)
      refine hst.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [slope_def_field, sub_zero, hε.1.le, hε.2, and_self, ↓reduceDIte]
      have hpot_m : (∑ j : Fin M.m, ∫ v in rVec j..1,
            (1 - (effDist M θ j v + ε * (effDist M θ' j v - effDist M θ j v)) ^ M.n)) =
          potential M rVec (θ.mix θ' ε hε.1.le hε.2) := by
        unfold potential; apply Finset.sum_congr rfl; intro j _
        apply intervalIntegral.integral_congr; intro v hv
        rw [uIcc_of_le (hrVec1 j)] at hv
        dsimp only
        rw [effDist_mix θ θ' hε.1.le hε.2 j hv.2]; ring
      have hpot_0 : (∑ j : Fin M.m, ∫ v in rVec j..1,
            (1 - (effDist M θ j v + 0 * (effDist M θ' j v - effDist M θ j v)) ^ M.n)) =
          potential M rVec θ := by
        unfold potential; apply Finset.sum_congr rfl; intro j _
        apply intervalIntegral.integral_congr; intro v _; ring
      rw [hpot_m, hpot_0]
    have htend : Tendsto (fun ε : ℝ =>
        (if h : 0 ≤ ε ∧ ε ≤ 1 then
          (apExogPot M p₁ p₂ x₁ x₂ (effDistToC M (θ.mix θ' ε h.1 h.2) 0) -
           apExogPot M p₁ p₂ x₁ x₂ (effDistToC M θ 0)) / ε
         else 0))
        (𝓝[Ioc (0 : ℝ) 1] 0)
        (𝓝 (((M.n : ℝ) * ∑ j : Fin M.m,
          ∫ v in M.a..1, (θ'.θ j v - θ.θ j v) *
            surplus M (SPA (rVec j) (hrVec0 j) (hrVec1 j)) (effDist M θ j) v * M.f v) + Dlin)) := by
      have hsum_t := hslope_pot.add (tendsto_const_nhds (x := Dlin))
      refine hsum_t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [hε.1.le, hε.2, and_self, ↓reduceDIte]
      rw [hpot_eq (θ.mix θ' ε hε.1.le hε.2), hpot_eq θ]
      have hl1 := hlin_mix p₁ 0 ε hε.1.le hε.2
      have hl2 := hlin_mix p₂ (rivalIdx M) ε hε.1.le hε.2
      dsimp only [Dlin]
      have hne : ε ≠ 0 := hε.1.ne'
      field_simp [hne]
      have hm1 := congr_arg (fun z => (M.n : ℝ) * x₁ * z) hl1
      have hm2 := congr_arg (fun z => (M.n : ℝ) * x₂ * z) hl2
      linarith
    have hneBot : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := left_nhdsWithin_Ioc_neBot zero_lt_one
    have hle0 : ((M.n : ℝ) * ∑ j : Fin M.m,
          ∫ v in M.a..1, (θ'.θ j v - θ.θ j v) *
            surplus M (SPA (rVec j) (hrVec0 j) (hrVec1 j)) (effDist M θ j) v * M.f v) + Dlin ≤ 0 := by
      apply le_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [hε.1.le, hε.2, and_self, ↓reduceDIte]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax_θ _)) hε.1.le
    -- Identify LHS with `n * ∑ j, ∫ (θ'_j - θ_j) * s_j * f`
    have hsum_eq : (M.n : ℝ) * ∑ j : Fin M.m, ∫ u in M.a..1, (θ'.θ j u - θ.θ j u) * s j u * M.f u =
        ((M.n : ℝ) * ∑ j : Fin M.m,
          ∫ v in M.a..1, (θ'.θ j v - θ.θ j v) *
            surplus M (SPA (rVec j) (hrVec0 j) (hrVec1 j)) (effDist M θ j) v * M.f v) + Dlin := by
      have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin_eq_zero_or_rivalIdx M hm j
      rw [huniv, Finset.sum_pair (rivalIdx_ne_zero M).symm, Finset.sum_pair (rivalIdx_ne_zero M).symm]
      have hdg_int : ∀ j : Fin M.m, IntervalIntegrable (fun u => (θ'.θ j u - θ.θ j u) * M.f u) volume M.a 1 := fun j => by
        have hsub := (θ'.mul_f_intervalIntegrable j M.ha1.le le_rfl).sub (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl)
        have heq : (fun u => θ'.θ j u * M.f u - θ.θ j u * M.f u) = fun u => (θ'.θ j u - θ.θ j u) * M.f u := by
          ext u; ring
        rwa [heq] at hsub
      have hterm : ∀ (p : APParam) (j : Fin M.m) (xj : ℝ),
          xj = poolAvg M.n (effDist M θ j p.r) (effDist M θ j p.β) →
          ∫ u in M.a..1, (θ'.θ j u - θ.θ j u) * surplus M (apMech p) (effDist M θ j) u * M.f u =
            (∫ u in M.a..1, (θ'.θ j u - θ.θ j u) * surplus M (SPA p.β p.hβ0 p.hβ1) (effDist M θ j) u * M.f u) +
            xj * ∫ v in p.r..p.β, (effDist M θ j v - effDist M θ' j v) := by
        intro p j xj hxj
        rw [hlin_fubini p j θ', ← intervalIntegral.integral_const_mul]
        have hs_cont : ContinuousOn (surplus M (SPA p.β p.hβ0 p.hβ1) (effDist M θ j)) (uIcc M.a 1) := by
          rw [uIcc_of_le M.ha1.le]
          exact (surplus_continuousOn M _ _ (vs_effDist_monotoneOn θ j)
            (fun v hv => effDist_nonneg θ j hv) (fun v hv => effDist_le_one θ j hv)).mono Icc_subset_Iic_self
        have hi1 : IntervalIntegrable (fun u => (θ'.θ j u - θ.θ j u) *
            surplus M (SPA p.β p.hβ0 p.hβ1) (effDist M θ j) u * M.f u) volume M.a 1 :=
          ((hdg_int j).mul_continuousOn hs_cont).congr_ae (Filter.Eventually.of_forall fun u => by ring)
        have hmx_cont : ContinuousOn (fun u => xj * ((max u p.r - p.r) - (max u p.β - p.β))) (uIcc M.a 1) :=
          (continuous_const.mul (((continuous_id.max continuous_const).sub continuous_const).sub
            ((continuous_id.max continuous_const).sub continuous_const))).continuousOn
        have hi2 : IntervalIntegrable (fun u => xj * ((θ'.θ j u - θ.θ j u) * M.f u *
            ((max u p.r - p.r) - (max u p.β - p.β)))) volume M.a 1 :=
          ((hdg_int j).mul_continuousOn hmx_cont).congr_ae (Filter.Eventually.of_forall fun u => by ring)
        rw [← intervalIntegral.integral_add hi1 hi2]
        apply intervalIntegral.integral_congr; intro u hu
        rw [uIcc_of_le M.ha1.le] at hu
        dsimp only
        rw [hs_decomp p j xj hxj u hu]; ring
      have ht0 := hterm p₁ 0 x₁ hx₁_eq
      have ht1 := hterm p₂ (rivalIdx M) x₂ hx₂_eq
      dsimp only [s, duopolyAPProfile, rVec, Dlin]
      simp only [ite_true, ite_eq_right_iff.mpr (fun h => absurd h (rivalIdx_ne_zero M))]
      rw [ht0, ht1]; ring
    linarith
  -- Apply `hdir_le` to `argmaxVisit` to conclude `IsSR`!
  have hs_cont : ∀ j, ContinuousOn (s j) (Iic 1) := fun j =>
    surplus_continuousOn M _ _ (vs_effDist_monotoneOn θ j)
      (fun v hv => effDist_nonneg θ j hv) (fun v hv => effDist_le_one θ j hv)
  let s_cl : Fin M.m → ℝ → ℝ := fun j v => s j (min v 1)
  have hs_cl_meas : ∀ j, Measurable (s_cl j) := fun j =>
    ((hs_cont j).comp_continuous (continuous_id.min continuous_const) fun x => min_le_right x 1).measurable
  let θ_br := argmaxVisit M s_cl hs_cl_meas
  have hle := hdir_le θ_br
  have hint_j : ∀ j : Fin M.m,
      IntervalIntegrable (fun u => (θ_br.θ j u - θ.θ j u) * s j u * M.f u) volume M.a 1 := by
    intro j
    have hsub := (θ_br.mul_f_intervalIntegrable j M.ha1.le le_rfl).sub (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl)
    have h1 : IntervalIntegrable (fun u => (θ_br.θ j u - θ.θ j u) * M.f u) volume M.a 1 := by
      have heq : (fun u => θ_br.θ j u * M.f u - θ.θ j u * M.f u) = fun u => (θ_br.θ j u - θ.θ j u) * M.f u := by
        ext u; ring
      rwa [heq] at hsub
    have hsc : ContinuousOn (s j) (uIcc M.a 1) := by
      rw [uIcc_of_le M.ha1.le]; exact (hs_cont j).mono Icc_subset_Iic_self
    exact (h1.mul_continuousOn hsc).congr_ae (Filter.Eventually.of_forall fun u => by ring)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hint_j j)] at hle
  have hint_le0 : ∫ u in M.a..1, (∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle M.n_pos_real
  have hnn_integrand : ∀ u ∈ Icc M.a 1,
      0 ≤ ∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u := by
    intro u hu
    have hcl_eq : ∀ j, s_cl j u = s j u := fun j => by dsimp [s_cl]; rw [min_eq_left hu.2]
    have hbr_ge : ∀ k : Fin M.m, s k u ≤ ∑ j : Fin M.m, θ_br.θ j u * s j u := fun k => by
      have h := argmaxVisit_sum_eq_max M s_cl hs_cl_meas hu k
      simpa only [hcl_eq] using h
    have hsum_le : ∑ j : Fin M.m, θ.θ j u * s j u ≤ ∑ j : Fin M.m, θ_br.θ j u * s j u := by
      calc ∑ j : Fin M.m, θ.θ j u * s j u
          ≤ ∑ j : Fin M.m, θ.θ j u * (∑ l : Fin M.m, θ_br.θ l u * s l u) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbr_ge j) (θ.hnonneg j u)
        _ = (∑ j : Fin M.m, θ.θ j u) * (∑ l : Fin M.m, θ_br.θ l u * s l u) := (Finset.sum_mul _ _ _).symm
        _ = ∑ l : Fin M.m, θ_br.θ l u * s l u := by rw [θ.hsum u hu, one_mul]
    have hrew : ∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u =
        (∑ j : Fin M.m, θ_br.θ j u * s j u - ∑ j : Fin M.m, θ.θ j u * s j u) * M.f u := by
      rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]; exact mul_nonneg (sub_nonneg.mpr hsum_le) (M.hf_pos u hu).le
  have hzero_ae : ∀ᵐ u ∂(volume.restrict (Icc M.a 1)),
      ∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u = 0 := by
    have hint_sum : IntervalIntegrable (fun u => ∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u)
        volume M.a 1 :=
      (IntervalIntegrable.sum Finset.univ (fun j _ => hint_j j)).congr_ae
        (Filter.Eventually.of_forall fun u => by simp)
    have hint_on : IntegrableOn (fun u => ∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u)
        (Icc M.a 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le).mp hint_sum
    have hint_eq0 : ∫ u in Icc M.a 1, (∑ j : Fin M.m, (θ_br.θ j u - θ.θ j u) * s j u * M.f u) = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le M.ha1.le]
      exact le_antisymm hint_le0 (intervalIntegral.integral_nonneg M.ha1.le hnn_integrand)
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnn_integrand))
      hint_on).mp hint_eq0
  filter_upwards [hzero_ae, ae_restrict_mem measurableSet_Icc] with u hu0 hu j k hjpos
  have hcl_eq : ∀ l, s_cl l u = s l u := fun l => by dsimp [s_cl]; rw [min_eq_left hu.2]
  have hbr_ge : ∀ l : Fin M.m, s l u ≤ ∑ i : Fin M.m, θ_br.θ i u * s i u := fun l => by
    have h := argmaxVisit_sum_eq_max M s_cl hs_cl_meas hu l
    simpa only [hcl_eq] using h
  have hrew : ∑ i : Fin M.m, (θ_br.θ i u - θ.θ i u) * s i u * M.f u =
      (∑ i : Fin M.m, θ_br.θ i u * s i u - ∑ i : Fin M.m, θ.θ i u * s i u) * M.f u := by
    rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrew] at hu0
  have hdiff0 : ∑ i : Fin M.m, θ_br.θ i u * s i u - ∑ i : Fin M.m, θ.θ i u * s i u = 0 :=
    (mul_eq_zero.mp hu0).resolve_right (M.hf_pos u hu).ne'
  set M_max := ∑ i : Fin M.m, θ_br.θ i u * s i u
  have hsum_eq : ∑ i : Fin M.m, θ.θ i u * (M_max - s i u) = 0 := by
    have : ∑ i : Fin M.m, θ.θ i u * (M_max - s i u) =
        (∑ i : Fin M.m, θ.θ i u) * M_max - ∑ i : Fin M.m, θ.θ i u * s i u := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, θ.hsum u hu, one_mul]; linarith
  have hterm0 : θ.θ j u * (M_max - s j u) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (θ.hnonneg i u) (sub_nonneg.mpr (hbr_ge i))).mp hsum_eq j (Finset.mem_univ j)
  have hsj_eq : s j u = M_max := by
    have := (mul_eq_zero.mp hterm0).resolve_left hjpos.ne'; linarith
  change s k u ≤ s j u
  rw [hsj_eq]; exact hbr_ge k

end DuopolyAPExistence

/-! ### Section 4: Theorem S2.4 (Duopoly Asking-Price Uniqueness) and Joint Continuity -/

section DuopolyAPUniqueness

/-- Elementary pool ratio monotonicity (Property (G1)):
for `n ≥ 2` and `0 ≤ y < y' ≤ z' < z`, `poolAvg n y z / z^(n-1) < poolAvg n y' z' / z'^(n-1)`. -/
lemma duopoly_poolAvg_div_pow_strictMono {n : ℕ} (hn : 2 ≤ n) {y y' z z' : ℝ}
    (hy : 0 ≤ y) (hyy' : y < y') (hy'z' : y' ≤ z') (hz'z : z' < z) :
    poolAvg n y z / z ^ (n - 1) < poolAvg n y' z' / z' ^ (n - 1) := by
  have hz'pos : 0 < z' := lt_of_le_of_lt hy (lt_of_lt_of_le hyy' hy'z')
  have hzpos : 0 < z := lt_trans hz'pos hz'z
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : ∀ a b : ℝ, 0 < b →
      poolAvg n a b / b ^ (n - 1) = (∑ k ∈ Finset.range n, (a / b) ^ k) / n := by
    intro a b hb
    rw [poolAvg_eq_sum n (by omega), div_right_comm, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
    have hpow : b ^ (n - 1) = b ^ k * b ^ (n - 1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpow, div_pow, mul_div_mul_right _ _ (pow_ne_zero _ hb.ne')]
  rw [hsum y z hzpos, hsum y' z' hz'pos]
  apply div_lt_div_of_pos_right _ hnR
  have hrat_lt : y / z < y' / z' := by
    rw [div_lt_div_iff₀ hzpos hz'pos]
    have h1 : y * z' < y' * z' := mul_lt_mul_of_pos_right hyy' hz'pos
    have h2 : y' * z' < y' * z := mul_lt_mul_of_pos_left hz'z (lt_of_le_of_lt hy hyy')
    linarith
  have hrat_nn : 0 ≤ y / z := div_nonneg hy hzpos.le
  apply Finset.sum_lt_sum
  · intro k _
    exact pow_le_pow_left₀ hrat_nn hrat_lt.le k
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hrat_lt⟩

/-- Elementary pool jump bound (Property (G2)):
for `n ≥ 2` and `0 ≤ y' < y ≤ z < z'`, `poolAvg n y' z' - poolAvg n y z < z'^(n-1) - z^(n-1)`. -/
lemma duopoly_poolAvg_sub_lt_pow_sub {n : ℕ} (hn : 2 ≤ n) {y y' z z' : ℝ}
    (hy' : 0 ≤ y') (hy'y : y' < y) (hyz : y ≤ z) (hzz' : z < z') :
    poolAvg n y' z' - poolAvg n y z < z' ^ (n - 1) - z ^ (n - 1) := by
  have hy : 0 ≤ y := hy'.trans hy'y.le
  have hz : 0 ≤ z := hy.trans hyz
  have hz' : 0 ≤ z' := hz.trans hzz'.le
  have h1 : poolAvg n y' z' < poolAvg n y z' := poolAvg_strictMono_left hn hy' hz' hy'y
  have h2 : poolAvg n y z' - poolAvg n y z ≤ z' ^ (n - 1) - z ^ (n - 1) := by
    rw [poolAvg_eq_sum n (by omega), poolAvg_eq_sum n (by omega), ← sub_div, ← Finset.sum_sub_distrib]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hnR]
    calc ∑ k ∈ Finset.range n, (y ^ k * z' ^ (n - 1 - k) - y ^ k * z ^ (n - 1 - k))
        ≤ ∑ _k ∈ Finset.range n, (z' ^ (n - 1) - z ^ (n - 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
          have hsub_nn : 0 ≤ z' ^ (n - 1 - k) - z ^ (n - 1 - k) :=
            sub_nonneg.mpr (pow_le_pow_left₀ hz hzz'.le _)
          have hstep1 : y ^ k * (z' ^ (n - 1 - k) - z ^ (n - 1 - k)) ≤
              z ^ k * (z' ^ (n - 1 - k) - z ^ (n - 1 - k)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyz k) hsub_nn
          have hpowz : z ^ k * z ^ (n - 1 - k) = z ^ (n - 1) := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          have hpowz' : z' ^ k * z' ^ (n - 1 - k) = z' ^ (n - 1) := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          have hstep2 : z ^ k * z' ^ (n - 1 - k) ≤ z' ^ (n - 1) := by
            rw [← hpowz']
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzz'.le k) (pow_nonneg hz' _)
          linarith
      _ = (z' ^ (n - 1) - z ^ (n - 1)) * n := by simp; ring
  linarith

/-- Convexity of `x ↦ x^(n-1)` on `[0, ∞)` in algebraic increment form:
for `0 ≤ u ≤ u'` and `0 ≤ h ≤ h'`, `u'^(n-1) - u^(n-1) ≤ (u'+h')^(n-1) - (u+h)^(n-1)`. -/
lemma pow_diff_mono_shift {n : ℕ} (_hn : 2 ≤ n) {u u' h h' : ℝ}
    (hu : 0 ≤ u) (huu' : u ≤ u') (hh : 0 ≤ h) (hhh' : h ≤ h') :
    u' ^ (n - 1) - u ^ (n - 1) ≤ (u' + h') ^ (n - 1) - (u + h) ^ (n - 1) := by
  have hu' : 0 ≤ u' := hu.trans huu'
  have h1 : (u' + h) ^ (n - 1) ≤ (u' + h') ^ (n - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : u' ^ (n - 1) - u ^ (n - 1) ≤ (u' + h) ^ (n - 1) - (u + h) ^ (n - 1) := by
    have hgeom : ∀ a b : ℝ, b ^ (n - 1) - a ^ (n - 1) =
        (b - a) * ∑ k ∈ Finset.range (n - 1), b ^ k * a ^ (n - 2 - k) := by
      intro a b
      have h := geom_sum₂_mul b a (n - 1)
      have hsub : ∀ k ∈ Finset.range (n - 1), n - 1 - 1 - k = n - 2 - k := fun k _ => by omega
      have hsum_eq : ∑ k ∈ Finset.range (n - 1), b ^ k * a ^ (n - 1 - 1 - k) =
          ∑ k ∈ Finset.range (n - 1), b ^ k * a ^ (n - 2 - k) :=
        Finset.sum_congr rfl fun k hk => by rw [hsub k hk]
      rw [hsum_eq] at h
      linarith
    rw [hgeom u u', hgeom (u + h) (u' + h), show u' + h - (u + h) = u' - u by ring]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huu')
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul (pow_le_pow_left₀ hu' (by linarith) k)
      (pow_le_pow_left₀ hu (by linarith) _) (pow_nonneg hu _) (pow_nonneg (by linarith) _)
  linarith

/-- Surplus difference `σ = s_0 - s_1` for duopoly asking-price profile `(pA, pB)`. -/
noncomputable def apSigma (M : Market) (pA pB : APParam) (θ : VisitStrategy M) (v : ℝ) : ℝ :=
  surplus M (apMech pA) (effDist M θ 0) v - surplus M (apMech pB) (effDist M θ (rivalIdx M)) v

lemma apSigma_continuousOn (M : Market) (pA pB : APParam) (θ : VisitStrategy M) :
    ContinuousOn (apSigma M pA pB θ) (Iic 1) :=
  (surplus_continuousOn M _ _ (vs_effDist_monotoneOn θ 0)
    (fun _ h => effDist_nonneg θ 0 h) (fun _ h => effDist_le_one θ 0 h)).sub
  (surplus_continuousOn M _ _ (vs_effDist_monotoneOn θ (rivalIdx M))
    (fun _ h => effDist_nonneg θ (rivalIdx M) h) (fun _ h => effDist_le_one θ (rivalIdx M) h))

lemma apSigma_sub (M : Market) (pA pB : APParam) (θ : VisitStrategy M)
    {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    apSigma M pA pB θ v - apSigma M pA pB θ u =
      ∫ t in u..v, (alloc M (apMech pA) (effDist M θ 0) t -
        alloc M (apMech pB) (effDist M θ (rivalIdx M)) t) := by
  unfold apSigma
  have hA := surplus_sub M (apMech pA) (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
    (fun _ h => effDist_nonneg θ 0 h) hu hv
  have hB := surplus_sub M (apMech pB) (effDist M θ (rivalIdx M))
    (vs_effDist_monotoneOn θ (rivalIdx M)) (fun _ h => effDist_nonneg θ (rivalIdx M) h) hu hv
  have hiA := alloc_intervalIntegrable M (apMech pA) (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
    (fun _ h => effDist_nonneg θ 0 h) hu hv
  have hiB := alloc_intervalIntegrable M (apMech pB) (effDist M θ (rivalIdx M))
    (vs_effDist_monotoneOn θ (rivalIdx M)) (fun _ h => effDist_nonneg θ (rivalIdx M) h) hu hv
  rw [intervalIntegral.integral_sub hiA hiB]
  linarith

lemma apSigma_zero_of_le_min (M : Market) (pA pB : APParam) (θ : VisitStrategy M)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ min pA.r pB.r) : apSigma M pA pB θ v = 0 := by
  unfold apSigma
  rw [surplus_zero_of_le_r M (apMech pA) _ hv0 (by rw [apMech_r]; exact hv.trans (min_le_left _ _)),
      surplus_zero_of_le_r M (apMech pB) _ hv0 (by rw [apMech_r]; exact hv.trans (min_le_right _ _)),
      sub_self]

lemma apSigma_swapVisit (M : Market) (hm : M.m = 2) (pA pB : APParam) (θ : VisitStrategy M)
    (v : ℝ) :
    apSigma M pB pA (swapVisit M hm θ) v = -apSigma M pA pB θ v := by
  unfold apSigma
  have h0 : effDist M (swapVisit M hm θ) 0 = effDist M θ (rivalIdx M) :=
    funext fun u => effDist_swapVisit_zero M hm θ u
  have h1 : effDist M (swapVisit M hm θ) (rivalIdx M) = effDist M θ 0 :=
    funext fun u => effDist_swapVisit_rival M hm θ u
  rw [h0, h1]; ring

/-- In duopoly, SR implies `θ_0 = 1` a.e. where `σ > 0`, and `θ_0 = 0` a.e. where `σ < 0`. -/
lemma duopoly_ap_sr_ae (M : Market) (hm : M.m = 2) (pA pB : APParam) {θ : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ) :
    ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
      (0 < θ.θ 0 v → 0 ≤ apSigma M pA pB θ v) ∧
      (θ.θ 0 v < 1 → apSigma M pA pB θ v ≤ 0) := by
  filter_upwards [hSR, ae_restrict_mem measurableSet_Icc] with v hv hmem
  constructor
  · intro hpos
    have h := hv 0 (rivalIdx M) hpos
    dsimp only [duopolyAPProfile] at h
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))] at h
    unfold apSigma; linarith
  · intro hlt1
    have hsum := duopoly_theta_sum M hm θ hmem
    have hpos1 : 0 < θ.θ (rivalIdx M) v := by linarith
    have h := hv (rivalIdx M) 0 hpos1
    dsimp only [duopolyAPProfile] at h
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))] at h
    unfold apSigma; linarith

lemma duopoly_ap_effDist_const_of_sigma_neg (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    {u v : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (hneg : ∀ t ∈ Ioo u v, apSigma M pA pB θ t < 0) :
    effDist M θ 0 v = effDist M θ 0 u := by
  have hsub := effDist_sub θ 0 (huv.trans hv1) hv1
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc u v)), θ.θ 0 t * M.f t = 0 := by
    have hsr := duopoly_ap_sr_ae M hm pA pB hSR
    have h1 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
        (0 < θ.θ 0 t → 0 ≤ apSigma M pA pB θ t) ∧ (θ.θ 0 t < 1 → apSigma M pA pB θ t ≤ 0) :=
      (ae_restrict_iff' measurableSet_Icc).mp hsr
    have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h1, hne] with t ht htv hmem
    by_cases hta : t < M.a
    · rw [M.hf_below t hta, mul_zero]
    · have htIcc : t ∈ Icc M.a 1 := ⟨le_of_not_gt hta, hmem.2.trans hv1⟩
      have htIoo : t ∈ Ioo u v := ⟨hmem.1, lt_of_le_of_ne hmem.2 htv⟩
      have h0 : θ.θ 0 t = 0 := le_antisymm
        (by by_contra hgt; push Not at hgt; linarith [(ht htIcc).1 hgt, hneg t htIoo])
        (θ.hnonneg 0 t)
      rw [h0, zero_mul]
  have hint0 : ∫ t in u..v, θ.θ 0 t * M.f t = 0 := by
    rw [intervalIntegral.integral_of_le huv]
    exact MeasureTheory.integral_eq_zero_of_ae hae
  linarith

lemma duopoly_ap_effDist_full_of_sigma_pos (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    {u v : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (hpos : ∀ t ∈ Ioo u v, 0 < apSigma M pA pB θ t) :
    effDist M θ 0 v - effDist M θ 0 u = M.F v - M.F u := by
  have hsub := effDist_sub θ 0 (huv.trans hv1) hv1
  rw [hsub, ← M.integral_f (huv.trans hv1) hv1, intervalIntegral.integral_of_le huv,
      intervalIntegral.integral_of_le huv]
  apply MeasureTheory.integral_congr_ae
  have hsr := duopoly_ap_sr_ae M hm pA pB hSR
  have h1 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
      (0 < θ.θ 0 t → 0 ≤ apSigma M pA pB θ t) ∧ (θ.θ 0 t < 1 → apSigma M pA pB θ t ≤ 0) :=
    (ae_restrict_iff' measurableSet_Icc).mp hsr
  have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
  change ∀ᵐ t ∂(volume.restrict (Ioc u v)), θ.θ 0 t * M.f t = M.f t
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h1, hne] with t ht htv hmem
  by_cases hta : t < M.a
  · rw [M.hf_below t hta, mul_zero]
  · have htIcc : t ∈ Icc M.a 1 := ⟨le_of_not_gt hta, hmem.2.trans hv1⟩
    have htIoo : t ∈ Ioo u v := ⟨hmem.1, lt_of_le_of_ne hmem.2 htv⟩
    have hθ1 : θ.θ 0 t = 1 := le_antisymm (θ.le_one 0 htIcc)
      (by by_contra hlt; push Not at hlt; linarith [(ht htIcc).2 hlt, hpos t htIoo])
    rw [hθ1, one_mul]

/-- A.e. nonnegativity of `(θ'_0 - θ_0) * f * (σ' - σ)` for any two SR continuations. -/
lemma duopoly_ap_sr_dF_mul_dsigma_nonneg_ae (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v : ℝ} (hv1 : v ≤ 1) :
    ∀ᵐ t ∂(volume.restrict (Ioc u v)),
      0 ≤ ((θ'.θ 0 t - θ.θ 0 t) * M.f t) * (apSigma M pA pB θ' t - apSigma M pA pB θ t) := by
  have h1 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
      (0 < θ.θ 0 t → 0 ≤ apSigma M pA pB θ t) ∧ (θ.θ 0 t < 1 → apSigma M pA pB θ t ≤ 0) :=
    (ae_restrict_iff' measurableSet_Icc).mp (duopoly_ap_sr_ae M hm pA pB hSR)
  have h2 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
      (0 < θ'.θ 0 t → 0 ≤ apSigma M pA pB θ' t) ∧ (θ'.θ 0 t < 1 → apSigma M pA pB θ' t ≤ 0) :=
    (ae_restrict_iff' measurableSet_Icc).mp (duopoly_ap_sr_ae M hm pA pB hSR')
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h1, h2] with t ht ht' hmem
  by_cases hta : t < M.a
  · rw [M.hf_below t hta, mul_zero, zero_mul]
  · have htIcc : t ∈ Icc M.a 1 := ⟨le_of_not_gt hta, hmem.2.trans hv1⟩
    have hfnn : 0 ≤ M.f t := (M.hf_pos t htIcc).le
    rcases lt_trichotomy (θ'.θ 0 t) (θ.θ 0 t) with hlt | heq | hgt
    · have hθpos : 0 < θ.θ 0 t := lt_of_le_of_lt (θ'.hnonneg 0 t) hlt
      have hθ'lt : θ'.θ 0 t < 1 := lt_of_lt_of_le hlt (θ.le_one 0 htIcc)
      have hs : 0 ≤ apSigma M pA pB θ t := (ht htIcc).1 hθpos
      have hs' : apSigma M pA pB θ' t ≤ 0 := (ht' htIcc).2 hθ'lt
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hfnn) (by linarith)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hθ'pos : 0 < θ'.θ 0 t := lt_of_le_of_lt (θ.hnonneg 0 t) hgt
      have hθlt : θ.θ 0 t < 1 := lt_of_lt_of_le hgt (θ'.le_one 0 htIcc)
      have hs' : 0 ≤ apSigma M pA pB θ' t := (ht' htIcc).1 hθ'pos
      have hs : apSigma M pA pB θ t ≤ 0 := (ht htIcc).2 hθlt
      exact mul_nonneg (mul_nonneg (by linarith) hfnn) (by linarith)

/-- If `dσ > 0` on `(u, v)`, then `dF` is nondecreasing on `[u, v]`. -/
lemma duopoly_ap_dF_mono_of_dsigma_pos (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (hpos : ∀ t ∈ Ioo u v, 0 < apSigma M pA pB θ' t - apSigma M pA pB θ t) :
    effDist M θ' 0 u - effDist M θ 0 u ≤ effDist M θ' 0 v - effDist M θ 0 v := by
  have hsub' := effDist_sub θ' 0 (huv.trans hv1) hv1
  have hsub := effDist_sub θ 0 (huv.trans hv1) hv1
  have hint_sub : (effDist M θ' 0 v - effDist M θ 0 v) - (effDist M θ' 0 u - effDist M θ 0 u) =
      ∫ t in u..v, (θ'.θ 0 t - θ.θ 0 t) * M.f t := by
    have hi1 := θ'.mul_f_intervalIntegrable 0 (huv.trans hv1) hv1
    have hi2 := θ.mul_f_intervalIntegrable 0 (huv.trans hv1) hv1
    have hrew : (fun t => (θ'.θ 0 t - θ.θ 0 t) * M.f t) =
        fun t => θ'.θ 0 t * M.f t - θ.θ 0 t * M.f t := funext fun t => by ring
    rw [hrew, intervalIntegral.integral_sub hi1 hi2]
    linarith
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc u v)), 0 ≤ (θ'.θ 0 t - θ.θ 0 t) * M.f t := by
    have hprod := duopoly_ap_sr_dF_mul_dsigma_nonneg_ae M hm pA pB hSR hSR' (u := u) hv1
    have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
    rw [ae_restrict_iff' measurableSet_Ioc] at hprod ⊢
    filter_upwards [hprod, hne] with t ht htv hmem
    have hds : 0 < apSigma M pA pB θ' t - apSigma M pA pB θ t :=
      hpos t ⟨hmem.1, lt_of_le_of_ne hmem.2 htv⟩
    exact nonneg_of_mul_nonneg_left (ht hmem) hds
  have hnn : 0 ≤ ∫ t in u..v, (θ'.θ 0 t - θ.θ 0 t) * M.f t := by
    rw [intervalIntegral.integral_of_le huv]
    exact MeasureTheory.integral_nonneg_of_ae hae
  linarith

/-- Product `Ψ(v) = (FA' v - FA v) * (σ' v - σ v)` increment lower bound via Fubini IBP. -/
lemma duopoly_ap_psi_sub_ge (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1) :
    ∫ t in u..v, (effDist M θ' 0 t - effDist M θ 0 t) *
        ((alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
         (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)) ≤
      (effDist M θ' 0 v - effDist M θ 0 v) * (apSigma M pA pB θ' v - apSigma M pA pB θ v) -
      (effDist M θ' 0 u - effDist M θ 0 u) * (apSigma M pA pB θ' u - apSigma M pA pB θ u) := by
  let F : ℝ → ℝ := fun t => effDist M θ' 0 t - effDist M θ 0 t
  let G : ℝ → ℝ := fun t => apSigma M pA pB θ' t - apSigma M pA pB θ t
  let f : ℝ → ℝ := fun t => (θ'.θ 0 t - θ.θ 0 t) * M.f t
  let g : ℝ → ℝ := fun t =>
    (alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
    (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)
  have hf : IntervalIntegrable f volume u v := by
    have hsub := (θ'.mul_f_intervalIntegrable 0 (huv.trans hv1) hv1).sub
      (θ.mul_f_intervalIntegrable 0 (huv.trans hv1) hv1)
    exact hsub.congr_ae (Filter.Eventually.of_forall fun t => by dsimp [f]; ring)
  have hg : IntervalIntegrable g volume u v := by
    have hu1 : u ≤ 1 := huv.trans hv1
    have h1 := alloc_intervalIntegrable M (apMech pA) (effDist M θ' 0) (vs_effDist_monotoneOn θ' 0)
      (fun _ h => effDist_nonneg θ' 0 h) hu1 hv1
    have h2 := alloc_intervalIntegrable M (apMech pB) (effDist M θ' (rivalIdx M))
      (vs_effDist_monotoneOn θ' (rivalIdx M)) (fun _ h => effDist_nonneg θ' (rivalIdx M) h) hu1 hv1
    have h3 := alloc_intervalIntegrable M (apMech pA) (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
      (fun _ h => effDist_nonneg θ 0 h) hu1 hv1
    have h4 := alloc_intervalIntegrable M (apMech pB) (effDist M θ (rivalIdx M))
      (vs_effDist_monotoneOn θ (rivalIdx M)) (fun _ h => effDist_nonneg θ (rivalIdx M) h) hu1 hv1
    exact (h1.sub h2).sub (h3.sub h4)
  have hF_cont : ContinuousOn F (Icc u v) :=
    ((effDist_continuousOn θ' 0).sub (effDist_continuousOn θ 0)).mono
      (fun _ ht => ht.2.trans hv1)
  have hG_cont : ContinuousOn G (Icc u v) :=
    ((apSigma_continuousOn M pA pB θ').sub (apSigma_continuousOn M pA pB θ)).mono
      (fun _ ht => ht.2.trans hv1)
  have hF_eq : ∀ x ∈ Icc u v, F x - F u = ∫ s in u..x, f s := fun x hx => by
    have hx1 : x ≤ 1 := hx.2.trans hv1
    have hu1 : u ≤ 1 := huv.trans hv1
    have h1 := effDist_sub θ' 0 hu1 hx1
    have h2 := effDist_sub θ 0 hu1 hx1
    have hi1 := θ'.mul_f_intervalIntegrable 0 hu1 hx1
    have hi2 := θ.mul_f_intervalIntegrable 0 hu1 hx1
    have hrew : f = fun t => θ'.θ 0 t * M.f t - θ.θ 0 t * M.f t := funext fun t => by dsimp [f]; ring
    rw [hrew, intervalIntegral.integral_sub hi1 hi2]; dsimp [F]; linarith
  have hG_eq : ∀ x ∈ Icc u v, G x - G u = ∫ t in u..x, g t := fun x hx => by
    have hx1 : x ≤ 1 := hx.2.trans hv1
    have hu1 : u ≤ 1 := huv.trans hv1
    have h1 := apSigma_sub M pA pB θ' hu1 hx1
    have h2 := apSigma_sub M pA pB θ hu1 hx1
    have hi1 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ' 0) (vs_effDist_monotoneOn θ' 0)
      (fun _ h => effDist_nonneg θ' 0 h) hu1 hx1).sub
      (alloc_intervalIntegrable M (apMech pB) (effDist M θ' (rivalIdx M))
        (vs_effDist_monotoneOn θ' (rivalIdx M)) (fun _ h => effDist_nonneg θ' (rivalIdx M) h) hu1 hx1)
    have hi2 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
      (fun _ h => effDist_nonneg θ 0 h) hu1 hx1).sub
      (alloc_intervalIntegrable M (apMech pB) (effDist M θ (rivalIdx M))
        (vs_effDist_monotoneOn θ (rivalIdx M)) (fun _ h => effDist_nonneg θ (rivalIdx M) h) hu1 hx1)
    dsimp [G, g]
    rw [intervalIntegral.integral_sub hi1 hi2]; linarith
  have hibp := vs_indef_integral_mul_sub huv hf hg hF_cont hG_cont hF_eq hG_eq
  have hfG_int : IntervalIntegrable (fun t => f t * G t) volume u v :=
    hf.mul_continuousOn (by rwa [uIcc_of_le huv])
  have hFg_int : IntervalIntegrable (fun t => F t * g t) volume u v :=
    (hg.mul_continuousOn (by rwa [uIcc_of_le huv])).congr_ae
      (Filter.Eventually.of_forall fun t => mul_comm _ _)
  rw [intervalIntegral.integral_add hfG_int hFg_int] at hibp
  have hnn : 0 ≤ ∫ t in u..v, f t * G t := by
    rw [intervalIntegral.integral_of_le huv]
    exact MeasureTheory.integral_nonneg_of_ae
      (duopoly_ap_sr_dF_mul_dsigma_nonneg_ae M hm pA pB hSR hSR' hv1)
  change ∫ t in u..v, F t * g t ≤ F v * G v - F u * G u
  linarith

/-- Strict monotone-operator inequality at `βbar = max pA.β pB.β` (Lemma D.1(i) for `m = 2`). -/
lemma duopoly_ap_psi_top_le_zero (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ') :
    let βbar := max pA.β pB.β
    (effDist M θ' 0 βbar - effDist M θ 0 βbar) *
      (apSigma M pA pB θ' βbar - apSigma M pA pB θ βbar) ≤ 0 ∧
    ((∃ v ∈ Icc βbar 1, effDist M θ' 0 v ≠ effDist M θ 0 v) →
      (effDist M θ' 0 βbar - effDist M θ 0 βbar) *
        (apSigma M pA pB θ' βbar - apSigma M pA pB θ βbar) < 0) := by
  intro βbar
  have hβ1 : βbar ≤ 1 := max_le pA.hβ1 pB.hβ1
  have hpsi := duopoly_ap_psi_sub_ge M hm pA pB hSR hSR' hβ1 le_rfl
  rw [vs_effDist_one θ' 0, vs_effDist_one θ 0, sub_self, zero_mul, zero_sub] at hpsi
  let φ : ℝ → ℝ := fun t =>
    (effDist M θ' 0 t - effDist M θ 0 t) *
      (((effDist M θ' 0 t) ^ (M.n - 1) - (effDist M θ 0 t) ^ (M.n - 1)) +
       ((effDist M θ (rivalIdx M) t) ^ (M.n - 1) - (effDist M θ' (rivalIdx M) t) ^ (M.n - 1)))
  have hφ_eq : ∀ t ∈ Icc βbar 1,
      (effDist M θ' 0 t - effDist M θ 0 t) *
        ((alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
         (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)) = φ t := by
    intro t ht
    rw [alloc_apMech_ge_β M pA _ (le_trans (le_max_left _ _) ht.1),
        alloc_apMech_ge_β M pB _ (le_trans (le_max_right _ _) ht.1),
        alloc_apMech_ge_β M pA _ (le_trans (le_max_left _ _) ht.1),
        alloc_apMech_ge_β M pB _ (le_trans (le_max_right _ _) ht.1)]
    dsimp only [φ]; ring
  have hint_eq : ∫ t in βbar..1, (effDist M θ' 0 t - effDist M θ 0 t) *
        ((alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
         (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)) =
      ∫ t in βbar..1, φ t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hβ1] at ht; exact hφ_eq t ht
  rw [hint_eq] at hpsi
  have hφ_cont : ContinuousOn φ (Icc βbar 1) := by
    dsimp only [φ]
    have c1 := (effDist_continuousOn θ' 0).mono (fun _ (ht : _ ∈ Icc βbar 1) => ht.2)
    have c2 := (effDist_continuousOn θ 0).mono (fun _ (ht : _ ∈ Icc βbar 1) => ht.2)
    have c3 := (effDist_continuousOn θ (rivalIdx M)).mono (fun _ (ht : _ ∈ Icc βbar 1) => ht.2)
    have c4 := (effDist_continuousOn θ' (rivalIdx M)).mono (fun _ (ht : _ ∈ Icc βbar 1) => ht.2)
    exact (c1.sub c2).mul (((c1.pow _).sub (c2.pow _)).add ((c3.pow _).sub (c4.pow _)))
  have hφ_nn : ∀ t ∈ Icc βbar 1, 0 ≤ φ t := fun t ht => by
    dsimp only [φ]
    have hsum' := duopoly_effDist_sum M hm θ' ht.2
    have hsum := duopoly_effDist_sum M hm θ ht.2
    have h1 : 0 ≤ (effDist M θ' 0 t - effDist M θ 0 t) *
        ((effDist M θ' 0 t) ^ (M.n - 1) - (effDist M θ 0 t) ^ (M.n - 1)) := by
      rcases le_total (effDist M θ 0 t) (effDist M θ' 0 t) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ 0 ht.2) hle _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ' 0 ht.2) hle _))
    have h2 : 0 ≤ (effDist M θ' 0 t - effDist M θ 0 t) *
        ((effDist M θ (rivalIdx M) t) ^ (M.n - 1) - (effDist M θ' (rivalIdx M) t) ^ (M.n - 1)) := by
      have heq : effDist M θ' 0 t - effDist M θ 0 t =
          effDist M θ (rivalIdx M) t - effDist M θ' (rivalIdx M) t := by linarith
      rw [heq]
      rcases le_total (effDist M θ' (rivalIdx M) t) (effDist M θ (rivalIdx M) t) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ' (rivalIdx M) ht.2) hle _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx M) ht.2) hle _))
    linarith
  constructor
  · have hnn : 0 ≤ ∫ t in βbar..1, φ t := intervalIntegral.integral_nonneg hβ1 hφ_nn
    linarith
  · rintro ⟨v, hv, hne⟩
    have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 fun hv1 => by
      subst hv1; rw [vs_effDist_one θ' 0, vs_effDist_one θ 0] at hne; exact hne rfl
    have hβ_lt1 : βbar < 1 := lt_of_le_of_lt hv.1 hv_lt1
    have hφ_pos : 0 < φ v := by
      dsimp only [φ]
      have hsum' := duopoly_effDist_sum M hm θ' hv.2
      have hsum := duopoly_effDist_sum M hm θ hv.2
      have hpow_strict : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≠ b →
          0 < (b - a) * (b ^ (M.n - 1) - a ^ (M.n - 1)) := fun a b ha hb hab => by
        have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (pow_lt_pow_left₀ hlt ha hn1))
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr (pow_lt_pow_left₀ hgt hb hn1))
      have h1 := hpow_strict (effDist M θ 0 v) (effDist M θ' 0 v)
        (effDist_nonneg θ 0 hv.2) (effDist_nonneg θ' 0 hv.2) hne.symm
      have h2 : 0 ≤ (effDist M θ' 0 v - effDist M θ 0 v) *
          ((effDist M θ (rivalIdx M) v) ^ (M.n - 1) - (effDist M θ' (rivalIdx M) v) ^ (M.n - 1)) := by
        have heq : effDist M θ' 0 v - effDist M θ 0 v =
            effDist M θ (rivalIdx M) v - effDist M θ' (rivalIdx M) v := by linarith
        rw [heq]
        rcases le_total (effDist M θ' (rivalIdx M) v) (effDist M θ (rivalIdx M) v) with hle | hle
        · exact mul_nonneg (sub_nonneg.mpr hle)
            (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ' (rivalIdx M) hv.2) hle _))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
            (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx M) hv.2) hle _))
      linarith
    have hint_pos : 0 < ∫ t in βbar..1, φ t :=
      intervalIntegral.integral_pos hβ_lt1 hφ_cont (fun t ht => hφ_nn t ⟨ht.1.le, ht.2⟩)
        ⟨v, hv, hφ_pos⟩
    linarith

/-- On `[u, 1]` for any `u ∈ [max pA.β pB.β, 1]`, if `σ(u) ≤ 0`, then `σ(v) ≤ 0` on `[u, 1]`. -/
lemma duopoly_ap_top_sigma_le_zero (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    {u : ℝ} (hβu : max pA.β pB.β ≤ u) (_hu1 : u ≤ 1)
    (hσ0 : apSigma M pA pB θ u ≤ 0) :
    ∀ v ∈ Icc u 1, apSigma M pA pB θ v ≤ 0 := by
  have hσ_sub : ∀ {x y : ℝ}, u ≤ x → x ≤ y → y ≤ 1 →
      apSigma M pA pB θ y - apSigma M pA pB θ x =
        ∫ t in x..y, ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
    intro x y hux hxy hy1
    rw [apSigma_sub M pA pB θ (hxy.trans hy1) hy1]
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hxy] at ht; dsimp only
    rw [alloc_apMech_ge_β M pA _ (le_trans (le_max_left _ _) (hβu.trans (hux.trans ht.1))),
        alloc_apMech_ge_β M pB _ (le_trans (le_max_right _ _) (hβu.trans (hux.trans ht.1)))]
  by_contra hnot; push Not at hnot
  obtain ⟨v₁, hv₁, hσv₁⟩ := hnot
  let S : Set ℝ := {v ∈ Icc u v₁ | apSigma M pA pB θ v ≤ 0}
  have hS_ne : S.Nonempty := ⟨u, ⟨le_rfl, hv₁.1⟩, hσ0⟩
  have hS_bdd : BddAbove S := ⟨v₁, fun _ hx => hx.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (apSigma M pA pB θ) (Icc u v₁) :=
      (apSigma_continuousOn M pA pB θ).mono (fun _ ht => ht.2.trans hv₁.2)
    have hSeq : S = Icc u v₁ ∩ (apSigma M pA pB θ) ⁻¹' Iic 0 := by ext x; simp [S]
    rw [hSeq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set v₀ := sSup S
  have hv₀_mem : v₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hv₀_lt : v₀ < v₁ := lt_of_le_of_ne hv₀_mem.1.2 fun heq => by
    have := hv₀_mem.2; rw [heq] at this; linarith
  have hpos_left : ∀ v ∈ Ioc v₀ v₁, 0 < apSigma M pA pB θ v := fun v hv => by
    by_contra hle; push Not at hle
    have hmem : v ∈ S := ⟨⟨hv₀_mem.1.1.trans hv.1.le, hv.2⟩, hle⟩
    exact not_lt.mpr (le_csSup hS_bdd hmem) hv.1
  have hσv₀ : apSigma M pA pB θ v₀ = 0 := by
    apply le_antisymm hv₀_mem.2
    have : NeBot (𝓝[Ioc v₀ v₁] v₀) := left_nhdsWithin_Ioc_neBot hv₀_lt
    have hcont : ContinuousWithinAt (apSigma M pA pB θ) (Ioc v₀ v₁) v₀ :=
      ((apSigma_continuousOn M pA pB θ).continuousWithinAt (hv₀_mem.1.2.trans hv₁.2)).mono
        (fun _ hx => hx.2.trans hv₁.2)
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun v hv => (hpos_left v hv).le)
  let T : Set ℝ := {v ∈ Icc v₁ 1 | apSigma M pA pB θ v ≤ 0}
  have hv₂_ex : ∃ v₂ ∈ Icc v₁ 1,
      (∀ v ∈ Ioo v₀ v₂, 0 < apSigma M pA pB θ v) ∧ (v₂ = 1 ∨ apSigma M pA pB θ v₂ = 0) := by
    by_cases hT : T.Nonempty
    · have hT_bdd : BddBelow T := ⟨v₁, fun _ hx => hx.1.1⟩
      have hT_closed : IsClosed T := by
        have hcont : ContinuousOn (apSigma M pA pB θ) (Icc v₁ 1) :=
          (apSigma_continuousOn M pA pB θ).mono (fun _ ht => ht.2)
        have hTeq : T = Icc v₁ 1 ∩ (apSigma M pA pB θ) ⁻¹' Iic 0 := by ext x; simp [T]
        rw [hTeq]
        exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set v₂ := sInf T
      have hv₂_mem : v₂ ∈ T := hT_closed.csInf_mem hT hT_bdd
      have hv₁_lt : v₁ < v₂ := lt_of_le_of_ne hv₂_mem.1.1 fun heq => by
        have := hv₂_mem.2; rw [← heq] at this; linarith
      have hpos_all : ∀ v ∈ Ioo v₀ v₂, 0 < apSigma M pA pB θ v := fun v hv => by
        rcases le_or_gt v v₁ with hle | hgt
        · exact hpos_left v ⟨hv.1, hle⟩
        · by_contra hle0; push Not at hle0
          exact not_lt.mpr (csInf_le hT_bdd ⟨⟨hgt.le, hv.2.le.trans hv₂_mem.1.2⟩, hle0⟩) hv.2
      have hσv₂ : apSigma M pA pB θ v₂ = 0 := by
        apply le_antisymm hv₂_mem.2
        have hcont : ContinuousWithinAt (apSigma M pA pB θ) (Ioo v₀ v₂) v₂ :=
          ((apSigma_continuousOn M pA pB θ).continuousWithinAt hv₂_mem.1.2).mono
            (fun _ hx => hx.2.le.trans hv₂_mem.1.2)
        have : NeBot (𝓝[Ioo v₀ v₂] v₂) := right_nhdsWithin_Ioo_neBot (lt_trans hv₀_lt hv₁_lt)
        exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun v hv => (hpos_all v hv).le)
      exact ⟨v₂, hv₂_mem.1, hpos_all, Or.inr hσv₂⟩
    · refine ⟨1, ⟨hv₁.2, le_rfl⟩, fun v hv => ?_, Or.inl rfl⟩
      rcases le_or_gt v v₁ with hle | hgt
      · exact hpos_left v ⟨hv.1, hle⟩
      · by_contra hle0; push Not at hle0
        exact hT ⟨v, ⟨hgt.le, hv.2.le⟩, hle0⟩
  obtain ⟨v₂, hv₂, hpos_all, hv₂_case⟩ := hv₂_ex
  have hFA_ge : effDist M θ (rivalIdx M) v₀ ≤ effDist M θ 0 v₀ := by
    by_contra hlt; push Not at hlt
    have hcont : ContinuousWithinAt (fun t => effDist M θ 0 t - effDist M θ (rivalIdx M) t)
        (Icc v₀ v₁) v₀ :=
      (((effDist_continuousOn θ 0).sub (effDist_continuousOn θ (rivalIdx M))).continuousWithinAt
        (hv₀_mem.1.2.trans hv₁.2)).mono (fun _ ht => ht.2.trans hv₁.2)
    set ε := (effDist M θ (rivalIdx M) v₀ - effDist M θ 0 v₀) / 2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont ε (by dsimp [ε]; linarith)
    set t₁ := min (v₀ + δ / 2) v₁
    have hv₀_t₁ : v₀ < t₁ := lt_min (by linarith) hv₀_lt
    have ht₁_v₁ : t₁ ≤ v₁ := min_le_right _ _
    have hdiff := hσ_sub hv₀_mem.1.1 hv₀_t₁.le (ht₁_v₁.trans hv₁.2)
    have hneg_int : ∫ t in v₀..t₁,
        ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) ≤ 0 := by
      have hnn : 0 ≤ ∫ t in v₀..t₁,
          -((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_nonneg hv₀_t₁.le
        intro t ht
        have hdist : dist t v₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have : t ≤ v₀ + δ / 2 := ht.2.trans (min_le_left _ _)
          linarith
        have hlt_t : effDist M θ 0 t < effDist M θ (rivalIdx M) t := by
          have hb := hball ⟨ht.1, ht.2.trans ht₁_v₁⟩ hdist
          rw [Real.dist_eq] at hb
          have := (abs_lt.mp hb).2; dsimp [ε] at this; linarith
        have hpow := pow_le_pow_left₀ (effDist_nonneg θ 0 (ht.2.trans (ht₁_v₁.trans hv₁.2))) hlt_t.le (M.n - 1)
        linarith
      rw [intervalIntegral.integral_neg] at hnn; linarith
    have hpos_t₁ : 0 < apSigma M pA pB θ t₁ := hpos_left t₁ ⟨hv₀_t₁, ht₁_v₁⟩
    linarith
  have hFA_diff : ∀ v ∈ Icc v₀ v₂,
      effDist M θ 0 v - effDist M θ (rivalIdx M) v =
        (effDist M θ 0 v₀ - effDist M θ (rivalIdx M) v₀) + (M.F v - M.F v₀) := by
    intro v hv
    have hfull := duopoly_ap_effDist_full_of_sigma_pos M hm pA pB hSR hv.1 (hv.2.trans hv₂.2)
      (fun t ht => hpos_all t ⟨ht.1, lt_of_lt_of_le ht.2 hv.2⟩)
    have hsumv := duopoly_effDist_sum M hm θ (hv.2.trans hv₂.2)
    have hsum0 := duopoly_effDist_sum M hm θ (hv₀_mem.1.2.trans hv₁.2)
    linarith
  rcases hv₂_case with rfl | hσv₂
  · have h1 := hFA_diff 1 ⟨hv₀_lt.le.trans hv₁.2, le_rfl⟩
    rw [vs_effDist_one θ 0, vs_effDist_one θ (rivalIdx M), sub_self, M.hF_1] at h1
    have hFv₀_lt1 : M.F v₀ < 1 := by
      have hv₀_lt1 : v₀ < 1 := lt_of_lt_of_le hv₀_lt hv₁.2
      by_cases ha : v₀ ≤ M.a
      · rw [M.hF_below v₀ ha]; exact zero_lt_one
      · rw [← M.hF_1]
        exact M.F_strictMonoOn ⟨le_of_not_ge ha, hv₀_lt1.le⟩ ⟨M.ha1.le, le_rfl⟩ hv₀_lt1
    linarith
  · have hdiff := hσ_sub (hv₀_mem.1.1.trans hv₀_lt.le) hv₂.1 hv₂.2
    have hnn_int : 0 ≤ ∫ t in v₁..v₂,
        ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_nonneg hv₂.1
      intro t ht
      have hge := hFA_diff t ⟨hv₀_lt.le.trans ht.1, ht.2⟩
      have hFm : M.F v₀ ≤ M.F t := M.F_monotoneOn_Iic (hv₀_mem.1.2.trans hv₁.2)
        (ht.2.trans hv₂.2) (hv₀_lt.le.trans ht.1)
      have hFA_ge_t : effDist M θ (rivalIdx M) t ≤ effDist M θ 0 t := by linarith
      exact sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx M) (ht.2.trans hv₂.2))
        hFA_ge_t _)
    linarith

/-- Single-cutoff characterization on `[βbar, 1]` when `βbar < 1` and `σ(βbar) < 0`. -/
lemma duopoly_ap_top_cutoff_char (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hβ_lt1 : max pA.β pB.β < 1)
    (hσ_neg : apSigma M pA pB θ (max pA.β pB.β) < 0) :
    let βbar := max pA.β pB.β
    ∃ w ∈ Ioc (max βbar M.a) 1,
      effDist M θ 0 βbar = M.A w ∧
      (w < 1 → (-apSigma M pA pB θ βbar) / (effDist M θ 0 βbar) ^ (M.n - 1) =
        ∫ v in βbar..w, (1 - ((1 + 2 * M.F v - M.F w) / (1 + M.F w)) ^ (M.n - 1))) ∧
      (w = 1 → ∫ v in βbar..1, (1 - ((1 + 2 * M.F v - M.F 1) / (1 + M.F 1)) ^ (M.n - 1)) ≤
        (-apSigma M pA pB θ βbar) / (effDist M θ 0 βbar) ^ (M.n - 1)) := by
  set βbar := max pA.β pB.β
  have hβ1 : βbar ≤ 1 := hβ_lt1.le
  have hle0 := duopoly_ap_top_sigma_le_zero M hm pA pB hSR le_rfl hβ1 hσ_neg.le
  have hσ_sub : ∀ {x y : ℝ}, βbar ≤ x → x ≤ y → y ≤ 1 →
      apSigma M pA pB θ y - apSigma M pA pB θ x =
        ∫ t in x..y, ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
    intro x y hβx hxy hy1
    rw [apSigma_sub M pA pB θ (hxy.trans hy1) hy1]
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hxy] at ht; dsimp only
    rw [alloc_apMech_ge_β M pA _ (le_trans (le_max_left _ _) (hβx.trans ht.1)),
        alloc_apMech_ge_β M pB _ (le_trans (le_max_right _ _) (hβx.trans ht.1))]
  have hA_eq : ∀ v : ℝ, M.A v = (1 + M.F v) / 2 := fun v => by
    unfold Market.A; rw [hm]; push_cast; ring
  let Z : Set ℝ := {v ∈ Icc βbar 1 | apSigma M pA pB θ v = 0}
  by_cases hZ : Z.Nonempty
  · have hZ_bdd : BddBelow Z := ⟨βbar, fun _ hx => hx.1.1⟩
    have hZ_closed : IsClosed Z := by
      have hcont : ContinuousOn (apSigma M pA pB θ) (Icc βbar 1) :=
        (apSigma_continuousOn M pA pB θ).mono (fun _ ht => ht.2)
      have hZeq : Z = Icc βbar 1 ∩ (apSigma M pA pB θ) ⁻¹' {(0 : ℝ)} := by ext x; simp [Z]
      rw [hZeq]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    set w := sInf Z
    have hw_mem : w ∈ Z := hZ_closed.csInf_mem hZ hZ_bdd
    have hβ_lt_w : βbar < w := lt_of_le_of_ne hw_mem.1.1 fun heq => by
      have := hw_mem.2; rw [← heq] at this; linarith
    have hneg_lt : ∀ t ∈ Ioo βbar w, apSigma M pA pB θ t < 0 := fun t ht =>
      lt_of_le_of_ne (hle0 t ⟨ht.1.le, ht.2.le.trans hw_mem.1.2⟩) fun heq =>
        not_lt.mpr (csInf_le hZ_bdd ⟨⟨ht.1.le, ht.2.le.trans hw_mem.1.2⟩, heq⟩) ht.2
    have hFA_const : ∀ t ∈ Icc βbar w, effDist M θ 0 t = effDist M θ 0 w := fun t ht =>
      (duopoly_ap_effDist_const_of_sigma_neg M hm pA pB hSR ht.2 hw_mem.1.2
        (fun s hs => hneg_lt s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)).symm
    have hFAw_eq : effDist M θ 0 w = M.A w := by
      rcases eq_or_lt_of_le hw_mem.1.2 with hw1 | hw_lt1
      · rw [hw1, vs_effDist_one, hA_eq, M.hF_1]; ring
      · have hσ_zero_above : ∀ v ∈ Icc w 1, apSigma M pA pB θ v = 0 := fun v hv => by
          apply le_antisymm (hle0 v ⟨hw_mem.1.1.trans hv.1, hv.2⟩)
          have hSR_sw := isSR_swapVisit M hm pA pB hSR
          have hβ_sw : max pB.β pA.β ≤ w := by rw [max_comm]; exact hw_mem.1.1
          have hσ_sw : apSigma M pB pA (swapVisit M hm θ) w ≤ 0 := by
            rw [apSigma_swapVisit, hw_mem.2, neg_zero]
          have h := duopoly_ap_top_sigma_le_zero M hm pB pA hSR_sw hβ_sw hw_mem.1.2 hσ_sw v hv
          rw [apSigma_swapVisit] at h; linarith
        -- Continuous function `FA^(n-1) - FB^(n-1)` has zero integral on every `[w, v]`, hence `= 0` at `w`
        have hdiff_w : effDist M θ 0 w = effDist M θ (rivalIdx M) w := by
          by_contra hne
          have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
          have hpow_ne : (effDist M θ 0 w) ^ (M.n - 1) - (effDist M θ (rivalIdx M) w) ^ (M.n - 1) ≠ 0 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact (sub_neg.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ 0 hw_mem.1.2) hn1)).ne
            · exact (sub_pos.mpr (pow_lt_pow_left₀ hgt (effDist_nonneg θ (rivalIdx M) hw_mem.1.2) hn1)).ne'
          let φ : ℝ → ℝ := fun t =>
            (effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)
          have hφ_cont : ContinuousWithinAt φ (Icc w 1) w :=
            ((((effDist_continuousOn θ 0).pow _).sub ((effDist_continuousOn θ (rivalIdx M)).pow _)).continuousWithinAt
              hw_mem.1.2).mono (fun _ ht => ht.2)
          rcases lt_or_gt_of_ne hpow_ne with hlt | hgt
          · obtain ⟨δ, hδ, hball⟩ :=
              Metric.continuousWithinAt_iff.mp hφ_cont ((-φ w) / 2) (by dsimp [φ]; linarith)
            set t₁ := min (w + δ / 2) 1
            have hwt₁ : w < t₁ := lt_min (by linarith) hw_lt1
            have ht₁1 : t₁ ≤ 1 := min_le_right _ _
            have hint0 : ∫ t in w..t₁, φ t = 0 := by
              have h := hσ_sub hw_mem.1.1 hwt₁.le ht₁1
              rw [hσ_zero_above t₁ ⟨hwt₁.le, ht₁1⟩, hσ_zero_above w ⟨le_rfl, hw_mem.1.2⟩, sub_self] at h
              exact h.symm
            have hneg_cont : ContinuousOn (fun t => -φ t) (Icc w t₁) :=
              ((((effDist_continuousOn θ 0).pow _).sub ((effDist_continuousOn θ (rivalIdx M)).pow _)).neg).mono
                (fun _ ht => ht.2.trans ht₁1)
            have hneg_pos : ∀ t ∈ Icc w t₁, 0 < -φ t := fun t ht => by
              have hd : dist t w < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                linarith [ht.2.trans (min_le_left _ _)]
              have hb := hball ⟨ht.1, ht.2.trans ht₁1⟩ hd
              rw [Real.dist_eq] at hb
              have := (abs_lt.mp hb).2; linarith
            have hint_pos : 0 < ∫ t in w..t₁, (-φ t) :=
              intervalIntegral.integral_pos hwt₁ hneg_cont (fun t ht => (hneg_pos t ⟨ht.1.le, ht.2⟩).le)
                ⟨w, ⟨le_rfl, hwt₁.le⟩, hneg_pos w ⟨le_rfl, hwt₁.le⟩⟩
            rw [intervalIntegral.integral_neg, hint0, neg_zero] at hint_pos
            exact lt_irrefl _ hint_pos
          · obtain ⟨δ, hδ, hball⟩ :=
              Metric.continuousWithinAt_iff.mp hφ_cont (φ w / 2) (by dsimp [φ]; linarith)
            set t₁ := min (w + δ / 2) 1
            have hwt₁ : w < t₁ := lt_min (by linarith) hw_lt1
            have ht₁1 : t₁ ≤ 1 := min_le_right _ _
            have hint0 : ∫ t in w..t₁, φ t = 0 := by
              have h := hσ_sub hw_mem.1.1 hwt₁.le ht₁1
              rw [hσ_zero_above t₁ ⟨hwt₁.le, ht₁1⟩, hσ_zero_above w ⟨le_rfl, hw_mem.1.2⟩, sub_self] at h
              exact h.symm
            have hφ_c : ContinuousOn φ (Icc w t₁) :=
              (((effDist_continuousOn θ 0).pow _).sub ((effDist_continuousOn θ (rivalIdx M)).pow _)).mono
                (fun _ ht => ht.2.trans ht₁1)
            have hφ_p : ∀ t ∈ Icc w t₁, 0 < φ t := fun t ht => by
              have hd : dist t w < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                linarith [ht.2.trans (min_le_left _ _)]
              have hb := hball ⟨ht.1, ht.2.trans ht₁1⟩ hd
              rw [Real.dist_eq] at hb
              have := (abs_lt.mp hb).1; linarith
            have hint_pos : 0 < ∫ t in w..t₁, φ t :=
              intervalIntegral.integral_pos hwt₁ hφ_c (fun t ht => (hφ_p t ⟨ht.1.le, ht.2⟩).le)
                ⟨w, ⟨le_rfl, hwt₁.le⟩, hφ_p w ⟨le_rfl, hwt₁.le⟩⟩
            linarith
        have hsum := duopoly_effDist_sum M hm θ hw_mem.1.2
        rw [hA_eq]; linarith
    have hFAβ_eq : effDist M θ 0 βbar = M.A w := by rw [hFA_const βbar ⟨le_rfl, hβ_lt_w.le⟩, hFAw_eq]
    have hAw_pos : 0 < M.A w := by rw [hA_eq]; linarith [(M.F_mem_Icc_Iic hw_mem.1.2).1]
    have hratio_eq : (-apSigma M pA pB θ βbar) / (effDist M θ 0 βbar) ^ (M.n - 1) =
        ∫ v in βbar..w, (1 - ((1 + 2 * M.F v - M.F w) / (1 + M.F w)) ^ (M.n - 1)) := by
      have hdiff := hσ_sub le_rfl hβ_lt_w.le hw_mem.1.2
      rw [hw_mem.2, zero_sub] at hdiff
      rw [hFAβ_eq, hdiff, ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro v hv; rw [uIcc_of_le hβ_lt_w.le] at hv; dsimp only
      have hFAv : effDist M θ 0 v = M.A w := by rw [hFA_const v hv, hFAw_eq]
      have hFBv : effDist M θ (rivalIdx M) v = (1 + 2 * M.F v - M.F w) / 2 := by
        have hsum := duopoly_effDist_sum M hm θ (hv.2.trans hw_mem.1.2)
        rw [hFAv, hA_eq] at hsum; linarith
      rw [hFAv, hFBv, sub_div, div_self (pow_ne_zero _ hAw_pos.ne'), ← div_pow, hA_eq]
      congr 2; field_simp
    have hMa_lt_w : M.a < w := by
      by_contra hle; push Not at hle
      have hint0 : ∫ v in βbar..w, (1 - ((1 + 2 * M.F v - M.F w) / (1 + M.F w)) ^ (M.n - 1)) = 0 := by
        have : ∀ v ∈ uIcc βbar w, 1 - ((1 + 2 * M.F v - M.F w) / (1 + M.F w)) ^ (M.n - 1) = 0 := by
          intro v hv; rw [uIcc_of_le hβ_lt_w.le] at hv
          rw [M.hF_below v (hv.2.trans hle), M.hF_below w hle]; norm_num
        rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
      rw [hint0] at hratio_eq
      have hpos : 0 < (-apSigma M pA pB θ βbar) / (effDist M θ 0 βbar) ^ (M.n - 1) := by
        rw [hFAβ_eq]; exact div_pos (by linarith) (pow_pos hAw_pos _)
      linarith
    exact ⟨w, ⟨max_lt hβ_lt_w hMa_lt_w, hw_mem.1.2⟩, hFAβ_eq, fun _ => hratio_eq,
      fun hw1 => by rw [← hw1] at hratio_eq ⊢; exact hratio_eq.symm.le⟩
  · -- `Z` empty: `σ < 0` on `[βbar, 1]`, so `w = 1`
    have hneg_all : ∀ t ∈ Icc βbar 1, apSigma M pA pB θ t < 0 := fun t ht =>
      lt_of_le_of_ne (hle0 t ht) fun heq => hZ ⟨t, ht, heq⟩
    have hFA_const : ∀ t ∈ Icc βbar 1, effDist M θ 0 t = 1 := fun t ht => by
      rw [← vs_effDist_one θ 0]
      exact (duopoly_ap_effDist_const_of_sigma_neg M hm pA pB hSR ht.2 le_rfl
        (fun s hs => hneg_all s ⟨ht.1.trans hs.1.le, hs.2.le⟩)).symm
    refine ⟨1, ⟨max_lt hβ_lt1 M.ha1, le_rfl⟩, ?_, fun h => absurd h (lt_irrefl 1), fun _ => ?_⟩
    · rw [hFA_const βbar ⟨le_rfl, hβ1⟩, hA_eq, M.hF_1]; ring
    · rw [hFA_const βbar ⟨le_rfl, hβ1⟩, one_pow, div_one]
      have hdiff := hσ_sub le_rfl hβ1 le_rfl
      have hσ1_le : apSigma M pA pB θ 1 ≤ 0 := (hneg_all 1 ⟨hβ1, le_rfl⟩).le
      have hint_eq : ∫ t in βbar..1,
            ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) =
          ∫ v in βbar..1, (1 - ((1 + 2 * M.F v - M.F 1) / (1 + M.F 1)) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_congr
        intro v hv; rw [uIcc_of_le hβ1] at hv; dsimp only
        have hFAv := hFA_const v hv
        have hFBv : effDist M θ (rivalIdx M) v = M.F v := by
          have hsum := duopoly_effDist_sum M hm θ hv.2; linarith
        rw [hFAv, hFBv, one_pow, M.hF_1]
        congr 2; ring
      linarith

/-- Lemma S2.2 / Lemma D.1(ii) for `m = 2`: Top-of-market ratio monotonicity on `[βbar, 1]`. -/
lemma duopoly_ap_top_ratio_mono (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    (hβ_lt1 : max pA.β pB.β < 1)
    (hσ_lt : apSigma M pA pB θ (max pA.β pB.β) < apSigma M pA pB θ' (max pA.β pB.β))
    (hσ'_le : apSigma M pA pB θ' (max pA.β pB.β) ≤ 0)
    (hF_lt : effDist M θ' 0 (max pA.β pB.β) < effDist M θ 0 (max pA.β pB.β)) :
    (-apSigma M pA pB θ' (max pA.β pB.β)) / (effDist M θ' 0 (max pA.β pB.β)) ^ (M.n - 1) <
      (-apSigma M pA pB θ (max pA.β pB.β)) / (effDist M θ 0 (max pA.β pB.β)) ^ (M.n - 1) := by
  set βbar := max pA.β pB.β
  have hβ1 : βbar ≤ 1 := hβ_lt1.le
  have hσ_neg : apSigma M pA pB θ βbar < 0 := lt_of_lt_of_le hσ_lt hσ'_le
  have hA_eq : ∀ v : ℝ, M.A v = (1 + M.F v) / 2 := fun v => by
    unfold Market.A; rw [hm]; push_cast; ring
  obtain ⟨w, hw, hFAw, hrat_lt, hrat_eq1⟩ :=
    duopoly_ap_top_cutoff_char M hm pA pB hSR hβ_lt1 hσ_neg
  have hFA_pos : 0 < effDist M θ 0 βbar := by
    rw [hFAw, hA_eq]; linarith [(M.F_mem_Icc_Iic hw.2).1]
  -- If `σ'(βbar) = 0`, LHS is 0 and RHS > 0!
  rcases eq_or_lt_of_le hσ'_le with hσ'0 | hσ'_neg
  · rw [hσ'0, neg_zero, zero_div]
    exact div_pos (by linarith) (pow_pos hFA_pos _)
  · obtain ⟨w', hw', hFAw', hrat'_lt, _⟩ :=
      duopoly_ap_top_cutoff_char M hm pA pB hSR' hβ_lt1 hσ'_neg
    -- `FA'(βbar) < FA(βbar) ≤ 1` forces `w' < w ≤ 1` (hence `w' < 1`)
    have hw'_lt_w : w' < w := by
      have hMA_lt : M.A w' < M.A w := by linarith
      rw [hA_eq, hA_eq] at hMA_lt
      have hFlt : M.F w' < M.F w := by linarith
      by_contra hge; push Not at hge
      have := M.F_monotoneOn_Iic hw.2 hw'.2 hge
      linarith
    have hw'_lt1 : w' < 1 := lt_of_lt_of_le hw'_lt_w hw.2
    have hLHS := hrat'_lt hw'_lt1
    have hRHS_ge : ∫ v in βbar..w,
          (1 - ((1 + 2 * M.F v - M.F w) / (1 + M.F w)) ^ (M.n - 1)) ≤
        (-apSigma M pA pB θ βbar) / (effDist M θ 0 βbar) ^ (M.n - 1) := by
      rcases eq_or_lt_of_le hw.2 with rfl | hw_lt1
      · exact hrat_eq1 rfl
      · exact (hrat_lt hw_lt1).symm.le
    rw [hLHS]
    refine lt_of_lt_of_le ?_ hRHS_ge
    let g : ℝ → ℝ → ℝ := fun u v => 1 - ((1 + 2 * M.F v - M.F u) / (1 + M.F u)) ^ (M.n - 1)
    have hg_cont : ∀ u ∈ Icc M.a 1, ContinuousOn (g u) (Icc βbar u) := fun u hu => by
      have hFc : ContinuousOn M.F (Icc βbar u) :=
        M.F_continuousOn_Iic.mono (fun _ ht => ht.2.trans hu.2)
      dsimp only [g]
      exact continuousOn_const.sub ((((continuousOn_const.add (continuousOn_const.mul hFc)).sub
        continuousOn_const).div_const _).pow _)
    have hβ_w' : βbar ≤ w' := (le_max_left _ _).trans hw'.1.le
    have hsplit : ∫ v in βbar..w, g w v = (∫ v in βbar..w', g w v) + (∫ v in w'..w, g w v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont w ⟨(le_max_right _ _).trans hw.1.le, hw.2⟩).mono
          (Icc_subset_Icc le_rfl hw'_lt_w.le) |>.intervalIntegrable_of_Icc hβ_w')
        ((hg_cont w ⟨(le_max_right _ _).trans hw.1.le, hw.2⟩).mono
          (Icc_subset_Icc hβ_w' le_rfl) |>.intervalIntegrable_of_Icc hw'_lt_w.le)).symm
    have hFw'_lt_Fw : M.F w' < M.F w :=
      M.F_strictMonoOn ⟨(le_max_right _ _).trans hw'.1.le, hw'.2⟩
        ⟨(le_max_right _ _).trans hw.1.le, hw.2⟩ hw'_lt_w
    have hfirst_le : ∫ v in βbar..w', g w' v ≤ ∫ v in βbar..w', g w v := by
      apply intervalIntegral.integral_mono_on hβ_w'
        ((hg_cont w' ⟨(le_max_right _ _).trans hw'.1.le, hw'.2⟩).intervalIntegrable_of_Icc hβ_w')
        (((hg_cont w ⟨(le_max_right _ _).trans hw.1.le, hw.2⟩).mono
          (Icc_subset_Icc le_rfl hw'_lt_w.le)).intervalIntegrable_of_Icc hβ_w')
      intro v hv
      dsimp only [g]
      have hFv0 : 0 ≤ M.F v := (M.F_mem_Icc_Iic (hv.2.trans hw'.2)).1
      have hFw1 : M.F w ≤ 1 := (M.F_mem_Icc_Iic hw.2).2
      have hFw0 : 0 ≤ M.F w := (M.F_mem_Icc_Iic hw.2).1
      have hFw'0 : 0 ≤ M.F w' := (M.F_mem_Icc_Iic hw'.2).1
      have hnum_nn : 0 ≤ (1 + 2 * M.F v - M.F w) / (1 + M.F w) :=
        div_nonneg (by linarith) (by linarith)
      have hrat_le : (1 + 2 * M.F v - M.F w) / (1 + M.F w) ≤
          (1 + 2 * M.F v - M.F w') / (1 + M.F w') := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith [pow_le_pow_left₀ hnum_nn hrat_le (M.n - 1)]
    have hsecond_pos : 0 < ∫ v in w'..w, g w v := by
      have hgw_cont : ContinuousOn (g w) (Icc w' w) :=
        (hg_cont w ⟨(le_max_right _ _).trans hw.1.le, hw.2⟩).mono (Icc_subset_Icc hβ_w' le_rfl)
      have hgw_nn : ∀ v ∈ Icc w' w, 0 ≤ g w v := fun v hv => by
        dsimp only [g]
        have hFv0 : 0 ≤ M.F v := (M.F_mem_Icc_Iic (hv.2.trans hw.2)).1
        have hFv_le : M.F v ≤ M.F w := M.F_monotoneOn_Iic (hv.2.trans hw.2) hw.2 hv.2
        have hFw1 : M.F w ≤ 1 := (M.F_mem_Icc_Iic hw.2).2
        have hFw0 : 0 ≤ M.F w := (M.F_mem_Icc_Iic hw.2).1
        have hnn : 0 ≤ (1 + 2 * M.F v - M.F w) / (1 + M.F w) :=
          div_nonneg (by linarith) (by linarith)
        have hle1 : (1 + 2 * M.F v - M.F w) / (1 + M.F w) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith [pow_le_one₀ hnn hle1 (n := M.n - 1)]
      have hgw_pos_w' : 0 < g w w' := by
        dsimp only [g]
        have hFw'0 : 0 ≤ M.F w' := (M.F_mem_Icc_Iic hw'.2).1
        have hFw1 : M.F w ≤ 1 := (M.F_mem_Icc_Iic hw.2).2
        have hFw0 : 0 ≤ M.F w := (M.F_mem_Icc_Iic hw.2).1
        have hnn : 0 ≤ (1 + 2 * M.F w' - M.F w) / (1 + M.F w) :=
          div_nonneg (by linarith) (by linarith)
        have hlt1 : (1 + 2 * M.F w' - M.F w) / (1 + M.F w) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
        have hpow_lt1 : ((1 + 2 * M.F w' - M.F w) / (1 + M.F w)) ^ (M.n - 1) < 1 := by
          simpa using pow_lt_pow_left₀ hlt1 hnn hn1
        linarith
      exact intervalIntegral.integral_pos hw'_lt_w hgw_cont (fun v hv => hgw_nn v ⟨hv.1.le, hv.2⟩)
        ⟨w', ⟨le_rfl, hw'_lt_w.le⟩, hgw_pos_w'⟩
    change ∫ v in βbar..w', g w' v < ∫ v in βbar..w, g w v
    rw [hsplit]; linarith

/-- One-pool sign preservation (seller A is SPA, seller B has constant allocation diff `dxB ≤ 0`):
if `dF u ≥ 0`, `dσ u ≥ 0`, `dxB ≤ 0`, and `(dF u > 0 ∨ dσ u > 0 ∨ dxB < 0)`, then on `[u, v]`
we have `dF ≥ 0`, `dσ > 0` on `(u, v]`, and `dF v ≥ dF u` (and `dσ v > 0` if `dσ u > 0 ∨ u < v`). -/
lemma duopoly_ap_onePoolA_keep_nonneg (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v dxB : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (hdσ_eq : ∀ t ∈ Icc u v,
      (apSigma M pA pB θ' t - apSigma M pA pB θ t) -
      (apSigma M pA pB θ' u - apSigma M pA pB θ u) =
        ∫ s in u..t, (((effDist M θ' 0 s) ^ (M.n - 1) - (effDist M θ 0 s) ^ (M.n - 1)) - dxB))
    (hdFu : 0 ≤ effDist M θ' 0 u - effDist M θ 0 u)
    (hdσu : 0 ≤ apSigma M pA pB θ' u - apSigma M pA pB θ u)
    (hdxB : dxB ≤ 0)
    (hstrict : 0 < effDist M θ' 0 u - effDist M θ 0 u ∨
      0 < apSigma M pA pB θ' u - apSigma M pA pB θ u ∨ dxB < 0) :
    (∀ t ∈ Icc u v, 0 ≤ effDist M θ' 0 t - effDist M θ 0 t) ∧
    (∀ t ∈ Ioc u v, 0 < apSigma M pA pB θ' t - apSigma M pA pB θ t) ∧
    effDist M θ' 0 u - effDist M θ 0 u ≤ effDist M θ' 0 v - effDist M θ 0 v := by
  let dF : ℝ → ℝ := fun t => effDist M θ' 0 t - effDist M θ 0 t
  let dσ : ℝ → ℝ := fun t => apSigma M pA pB θ' t - apSigma M pA pB θ t
  let φ : ℝ → ℝ := fun s => ((effDist M θ' 0 s) ^ (M.n - 1) - (effDist M θ 0 s) ^ (M.n - 1)) - dxB
  have hdF_cont : ContinuousOn dF (Icc u v) :=
    ((effDist_continuousOn θ' 0).sub (effDist_continuousOn θ 0)).mono (fun _ ht => ht.2.trans hv1)
  have hdσ_cont : ContinuousOn dσ (Icc u v) :=
    ((apSigma_continuousOn M pA pB θ').sub (apSigma_continuousOn M pA pB θ)).mono
      (fun _ ht => ht.2.trans hv1)
  have hφ_cont : ContinuousOn φ (Icc u v) :=
    ((((effDist_continuousOn θ' 0).pow _).sub ((effDist_continuousOn θ 0).pow _)).sub
      continuousOn_const).mono (fun _ ht => ht.2.trans hv1)
  have hφ_nn_of_dF : ∀ s ∈ Icc u v, 0 ≤ dF s → 0 ≤ φ s := fun s hs hds => by
    have hpow : (effDist M θ 0 s) ^ (M.n - 1) ≤ (effDist M θ' 0 s) ^ (M.n - 1) :=
      pow_le_pow_left₀ (effDist_nonneg θ 0 (hs.2.trans hv1)) (by dsimp [dF] at hds; linarith) _
    dsimp [φ]; linarith
  -- Step 1: `dF ≥ 0` on `[u, v]`
  have hdF_nn : ∀ t ∈ Icc u v, 0 ≤ dF t := by
    by_contra hnot; push Not at hnot
    let Neg : Set ℝ := {t ∈ Icc u v | dF t < 0}
    have hNeg_ne : Neg.Nonempty := by obtain ⟨t, ht, hlt⟩ := hnot; exact ⟨t, ht, hlt⟩
    have hNeg_bdd : BddBelow Neg := ⟨u, fun _ hx => hx.1.1⟩
    set t₂ := sInf Neg
    have ht₂_mem : t₂ ∈ Icc u v :=
      ⟨le_csInf hNeg_ne fun _ hx => hx.1.1,
       csInf_le hNeg_bdd hNeg_ne.some_mem |>.trans hNeg_ne.some_mem.1.2⟩
    have hdF_ge_left : ∀ s ∈ Icc u t₂, 0 ≤ dF s := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · by_contra hlt0; push Not at hlt0
        rcases eq_or_lt_of_le ht₂_mem.1 with heq | hu_lt
        · rw [← heq] at hlt0; linarith
        · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
            (hdF_cont.continuousWithinAt ht₂_mem |>.mono (Icc_subset_Icc le_rfl ht₂_mem.2))
            ((-dF t₂) / 2) (by linarith)
          set s₁ := max u (t₂ - δ / 2)
          have hs₁_lt : s₁ < t₂ := max_lt hu_lt (by linarith)
          have hs₁_mem : s₁ ∈ Icc u t₂ := ⟨le_max_left _ _, hs₁_lt.le⟩
          have hd : dist s₁ t₂ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
            linarith [le_max_right u (t₂ - δ / 2)]
          have hb := hball hs₁_mem hd
          rw [Real.dist_eq] at hb
          have hneg1 : dF s₁ < 0 := by linarith [(abs_lt.mp hb).2]
          exact not_lt.mpr (csInf_le hNeg_bdd ⟨⟨hs₁_mem.1, hs₁_lt.le.trans ht₂_mem.2⟩, hneg1⟩) hs₁_lt
      · by_contra hlt0; push Not at hlt0
        exact not_lt.mpr (csInf_le hNeg_bdd ⟨⟨hs.1, hs.2.trans ht₂_mem.2⟩, hlt0⟩) hlt
    have hdF_t₂_le : dF t₂ ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hdF_cont.continuousWithinAt ht₂_mem |>.mono (Icc_subset_Icc ht₂_mem.1 le_rfl))
        (dF t₂ / 2) (by linarith)
      have hex : ∃ x ∈ Neg, x < t₂ + δ := exists_lt_of_csInf_lt hNeg_ne (by linarith)
      obtain ⟨x, hx, hxlt⟩ := hex
      have hx_ge : t₂ ≤ x := csInf_le hNeg_bdd hx
      have hd : dist x t₂ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]; linarith
      have hb := hball ⟨hx_ge, hx.1.2⟩ hd
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).1, hx.2]
    have hdF_t₂_eq0 : dF t₂ = 0 := le_antisymm hdF_t₂_le (hdF_ge_left t₂ ⟨ht₂_mem.1, le_rfl⟩)
    have ht₂_lt_v : t₂ < v := lt_of_le_of_ne ht₂_mem.2 fun heq => by
      obtain ⟨x, hx⟩ := hNeg_ne
      have hxle : x ≤ t₂ := hx.1.2.trans heq.symm.le
      have hxge : t₂ ≤ x := csInf_le hNeg_bdd hx
      have hxeq : x = t₂ := le_antisymm hxle hxge
      have hlt := hx.2
      rw [hxeq, hdF_t₂_eq0] at hlt
      exact lt_irrefl 0 hlt
    have hdσ_t₂_ge : dσ u ≤ dσ t₂ := by
      have h := hdσ_eq t₂ ht₂_mem
      have hnn : 0 ≤ ∫ s in u..t₂, φ s :=
        intervalIntegral.integral_nonneg ht₂_mem.1 fun s hs =>
          hφ_nn_of_dF s ⟨hs.1, hs.2.trans ht₂_mem.2⟩ (hdF_ge_left s hs)
      change dσ t₂ - dσ u = ∫ s in u..t₂, φ s at h
      linarith
    have hdσ_t₂_nn : 0 ≤ dσ t₂ := hdσu.trans hdσ_t₂_ge
    -- Either `dσ t₂ > 0`, or (`t₂ = u` and `dxB < 0`) so `dσ > 0` on `(t₂, t₂ + δ]`
    have hex_pos_right : ∃ δ > 0, ∀ s ∈ Ioo t₂ (min (t₂ + δ) v), 0 < dσ s := by
      rcases eq_or_lt_of_le hdσ_t₂_nn with hdσ0 | hdσ_pos
      · rcases eq_or_lt_of_le ht₂_mem.1 with hu_eq | hu_lt
        · -- `t₂ = u`: `dF u = 0`, `dσ u = 0`, so `dxB < 0`, hence `φ u = -dxB > 0`
          have hdFu0 : dF u = 0 := by rw [hu_eq, hdF_t₂_eq0]
          have hdσu0 : dσ u = 0 := by linarith
          have hdxB_lt : dxB < 0 := by
            rcases hstrict with h1 | h2 | h3
            · exfalso; change 0 < dF u at h1; linarith
            · exfalso; change 0 < dσ u at h2; linarith
            · exact h3
          have hφu_pos : 0 < φ u := by
            dsimp [φ]
            have hFeq : effDist M θ' 0 u = effDist M θ 0 u := by dsimp [dF] at hdFu0; linarith
            rw [hFeq, sub_self, zero_sub]; linarith
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
            (hφ_cont.continuousWithinAt ⟨le_rfl, huv⟩) (φ u / 2) (by linarith)
          refine ⟨δ, hδ, fun s hs => ?_⟩
          rw [← hu_eq] at hs
          have hsub := hdσ_eq s ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
          change dσ s - dσ u = ∫ x in u..s, φ x at hsub
          have hφ_c : ContinuousOn φ (Icc u s) :=
            hφ_cont.mono (Icc_subset_Icc le_rfl (hs.2.le.trans (min_le_right _ _)))
          have hφ_p : ∀ x ∈ Icc u s, 0 < φ x := fun x hx => by
            have hd : dist x u < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
              have hs_lt : s < u + δ := lt_of_lt_of_le hs.2 (min_le_left _ _)
              linarith [hx.2]
            have hb := hball ⟨hx.1, hx.2.trans (hs.2.le.trans (min_le_right _ _))⟩ hd
            rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
          have hint_pos : 0 < ∫ x in u..s, φ x :=
            intervalIntegral.integral_pos hs.1 hφ_c (fun x hx => (hφ_p x ⟨hx.1.le, hx.2⟩).le)
              ⟨u, ⟨le_rfl, hs.1.le⟩, hφ_p u ⟨le_rfl, hs.1.le⟩⟩
          linarith
        · -- `u < t₂` and `dσ t₂ = 0` contradicts `hstrict`!
          exfalso
          have hsub := hdσ_eq t₂ ht₂_mem
          change dσ t₂ - dσ u = ∫ s in u..t₂, φ s at hsub
          have hint0 : ∫ s in u..t₂, φ s = 0 := by
            have hnn : 0 ≤ ∫ s in u..t₂, φ s :=
              intervalIntegral.integral_nonneg hu_lt.le fun s hs =>
                hφ_nn_of_dF s ⟨hs.1, hs.2.trans ht₂_mem.2⟩ (hdF_ge_left s hs)
            linarith
          have hdσu0 : dσ u = 0 := by linarith
          have hφu_pos : 0 < φ u := by
            dsimp [φ]
            have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
            rcases hstrict with h1 | h2 | h3
            · have hlt : effDist M θ 0 u < effDist M θ' 0 u := by linarith
              have hplt := pow_lt_pow_left₀ hlt (effDist_nonneg θ 0 (huv.trans hv1)) hn1
              linarith
            · exfalso; change 0 < dσ u at h2; linarith
            · have hpow : (effDist M θ 0 u) ^ (M.n - 1) ≤ (effDist M θ' 0 u) ^ (M.n - 1) :=
                pow_le_pow_left₀ (effDist_nonneg θ 0 (huv.trans hv1)) (by linarith) _
              linarith
          have hint_pos : 0 < ∫ s in u..t₂, φ s :=
            intervalIntegral.integral_pos hu_lt
              (hφ_cont.mono (Icc_subset_Icc le_rfl ht₂_mem.2))
              (fun s hs => hφ_nn_of_dF s ⟨hs.1.le, hs.2.trans ht₂_mem.2⟩
                (hdF_ge_left s ⟨hs.1.le, hs.2⟩))
              ⟨u, ⟨le_rfl, hu_lt.le⟩, hφu_pos⟩
          linarith
      · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
          (hdσ_cont.continuousWithinAt ht₂_mem |>.mono (Icc_subset_Icc ht₂_mem.1 le_rfl))
          (dσ t₂ / 2) (by linarith)
        refine ⟨δ, hδ, fun s hs => ?_⟩
        have hd : dist s t₂ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          exact lt_of_lt_of_le hs.2 (min_le_left _ _) |> fun h => by linarith
        have hb := hball ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩ hd
        rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    obtain ⟨δ, hδ, hpos_r⟩ := hex_pos_right
    have hex : ∃ x ∈ Neg, x < min (t₂ + δ) v :=
      exists_lt_of_csInf_lt hNeg_ne (lt_min (by linarith) ht₂_lt_v)
    obtain ⟨x, hx, hxlt⟩ := hex
    have hx_ge : t₂ ≤ x := csInf_le hNeg_bdd hx
    have hmono := duopoly_ap_dF_mono_of_dsigma_pos M hm pA pB hSR hSR' hx_ge (hx.1.2.trans hv1)
      (fun s hs => hpos_r s ⟨hs.1, lt_trans hs.2 hxlt⟩)
    change dF t₂ ≤ dF x at hmono
    linarith [hx.2]
  -- Step 2: `dσ > 0` on `(u, v]`
  have hdσ_pos : ∀ t ∈ Ioc u v, 0 < dσ t := by
    intro t ht
    have hsub := hdσ_eq t ⟨ht.1.le, ht.2⟩
    change dσ t - dσ u = ∫ s in u..t, φ s at hsub
    have hnn_int : 0 ≤ ∫ s in u..t, φ s :=
      intervalIntegral.integral_nonneg ht.1.le fun s hs =>
        hφ_nn_of_dF s ⟨hs.1, hs.2.trans ht.2⟩ (hdF_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    rcases hstrict with h1 | h2 | h3
    · have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
      have hφu : 0 < φ u := by
        dsimp [φ]
        have hlt : effDist M θ 0 u < effDist M θ' 0 u := by linarith
        have hplt := pow_lt_pow_left₀ hlt (effDist_nonneg θ 0 (huv.trans hv1)) hn1
        linarith
      have hint_pos : 0 < ∫ s in u..t, φ s :=
        intervalIntegral.integral_pos ht.1 (hφ_cont.mono (Icc_subset_Icc le_rfl ht.2))
          (fun s hs => hφ_nn_of_dF s ⟨hs.1.le, hs.2.trans ht.2⟩ (hdF_nn s ⟨hs.1.le, hs.2.trans ht.2⟩))
          ⟨u, ⟨le_rfl, ht.1.le⟩, hφu⟩
      linarith
    · change 0 < dσ u at h2; linarith
    · have hφu : 0 < φ u := by
        dsimp [φ]
        have hpow : (effDist M θ 0 u) ^ (M.n - 1) ≤ (effDist M θ' 0 u) ^ (M.n - 1) :=
          pow_le_pow_left₀ (effDist_nonneg θ 0 (huv.trans hv1)) (by linarith) _
        linarith
      have hint_pos : 0 < ∫ s in u..t, φ s :=
        intervalIntegral.integral_pos ht.1 (hφ_cont.mono (Icc_subset_Icc le_rfl ht.2))
          (fun s hs => hφ_nn_of_dF s ⟨hs.1.le, hs.2.trans ht.2⟩ (hdF_nn s ⟨hs.1.le, hs.2.trans ht.2⟩))
          ⟨u, ⟨le_rfl, ht.1.le⟩, hφu⟩
      linarith
  exact ⟨hdF_nn, hdσ_pos, duopoly_ap_dF_mono_of_dsigma_pos M hm pA pB hSR hSR' huv hv1
    (fun t ht => hdσ_pos t ⟨ht.1, ht.2.le⟩)⟩

/-- One-pool `Ψ > 0` after largest nonnegative point (A is SPA, B is constant `dxB ≥ 0`):
if `dF u ≥ 0`, `dF v < 0`, `dxB ≥ 0`, then `Ψ(v) > 0`. -/
lemma duopoly_ap_onePoolA_neg_after_zero (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v dxB : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (halloc_eq : ∀ t ∈ Ioo u v,
      (alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
      (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t) =
        ((effDist M θ' 0 t) ^ (M.n - 1) - (effDist M θ 0 t) ^ (M.n - 1)) - dxB)
    (hdFu : 0 ≤ effDist M θ' 0 u - effDist M θ 0 u)
    (hdFv : effDist M θ' 0 v - effDist M θ 0 v < 0)
    (hdxB : 0 ≤ dxB) :
    0 < (effDist M θ' 0 v - effDist M θ 0 v) *
        (apSigma M pA pB θ' v - apSigma M pA pB θ v) := by
  let dF : ℝ → ℝ := fun t => effDist M θ' 0 t - effDist M θ 0 t
  have hdF_cont : ContinuousOn dF (Icc u v) :=
    ((effDist_continuousOn θ' 0).sub (effDist_continuousOn θ 0)).mono (fun _ ht => ht.2.trans hv1)
  let S : Set ℝ := {t ∈ Icc u v | 0 ≤ dF t}
  have hS_ne : S.Nonempty := ⟨u, ⟨le_rfl, huv⟩, hdFu⟩
  have hS_bdd : BddAbove S := ⟨v, fun _ hx => hx.1.2⟩
  have hS_closed : IsClosed S := by
    have hSeq : S = Icc u v ∩ dF ⁻¹' Ici 0 := by ext x; simp [S]
    rw [hSeq]
    exact hdF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set z₀ := sSup S
  have hz₀_mem : z₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hz₀_lt : z₀ < v := lt_of_le_of_ne hz₀_mem.1.2 fun heq => by
    have := hz₀_mem.2; rw [heq] at this; linarith
  have hneg_right : ∀ t ∈ Ioc z₀ v, dF t < 0 := fun t ht => by
    by_contra hge; push Not at hge
    exact not_lt.mpr (le_csSup hS_bdd ⟨⟨hz₀_mem.1.1.trans ht.1.le, ht.2⟩, hge⟩) ht.1
  have hdFz₀ : dF z₀ = 0 := by
    apply le_antisymm _ hz₀_mem.2
    have : NeBot (𝓝[Ioc z₀ v] z₀) := left_nhdsWithin_Ioc_neBot hz₀_lt
    have hcont : ContinuousWithinAt dF (Ioc z₀ v) z₀ :=
      (hdF_cont.continuousWithinAt hz₀_mem.1).mono (fun _ ht => ⟨hz₀_mem.1.1.trans ht.1.le, ht.2⟩)
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => (hneg_right t ht).le)
  have hpsi := duopoly_ap_psi_sub_ge M hm pA pB hSR hSR' hz₀_lt.le hv1
  change _ ≤ _ - dF z₀ * _ at hpsi
  rw [hdFz₀, zero_mul, sub_zero] at hpsi
  let ψ : ℝ → ℝ := fun t =>
    dF t * (((effDist M θ' 0 t) ^ (M.n - 1) - (effDist M θ 0 t) ^ (M.n - 1)) - dxB)
  have hint_eq : ∫ t in z₀..v, dF t *
        ((alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
         (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)) =
      ∫ t in z₀..v, ψ t := by
    rw [intervalIntegral.integral_of_le hz₀_lt.le, intervalIntegral.integral_of_le hz₀_lt.le]
    apply MeasureTheory.integral_congr_ae
    have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
    change ∀ᵐ t ∂(volume.restrict (Ioc z₀ v)),
      dF t * ((alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
              (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t)) = ψ t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with t htv hmem
    rw [halloc_eq t ⟨lt_of_le_of_lt hz₀_mem.1.1 hmem.1, lt_of_le_of_ne hmem.2 htv⟩]
  rw [hint_eq] at hpsi
  have hψ_cont : ContinuousOn ψ (Icc z₀ v) :=
    (hdF_cont.mono (Icc_subset_Icc hz₀_mem.1.1 le_rfl)).mul
      (((((effDist_continuousOn θ' 0).pow _).sub ((effDist_continuousOn θ 0).pow _)).sub
        continuousOn_const).mono (fun _ ht => ht.2.trans hv1))
  have hψ_nn : ∀ t ∈ Ioc z₀ v, 0 ≤ ψ t := fun t ht => by
    have hd := hneg_right t ht
    have hpow : (effDist M θ' 0 t) ^ (M.n - 1) ≤ (effDist M θ 0 t) ^ (M.n - 1) :=
      pow_le_pow_left₀ (effDist_nonneg θ' 0 (ht.2.trans hv1)) (by dsimp [dF] at hd; linarith) _
    dsimp [ψ]; nlinarith
  have hψ_pos_v : 0 < ψ v := by
    have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
    have hlt : effDist M θ' 0 v < effDist M θ 0 v := by linarith
    have hplt := pow_lt_pow_left₀ hlt (effDist_nonneg θ' 0 hv1) hn1
    dsimp [ψ, dF]; nlinarith
  have hint_pos : 0 < ∫ t in z₀..v, ψ t :=
    intervalIntegral.integral_pos hz₀_lt hψ_cont hψ_nn ⟨v, ⟨hz₀_lt.le, le_rfl⟩, hψ_pos_v⟩
  linarith

/-- Mirror of `duopoly_ap_onePoolA_keep_nonneg` when seller B is SPA and seller A has constant
allocation diff `dxA ≥ 0`, obtained directly via `swapVisit` + swapping `(θ, θ')`. -/
lemma duopoly_ap_onePoolB_keep_nonneg (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v dxA : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (hdσ_eq : ∀ t ∈ Icc u v,
      (apSigma M pA pB θ' t - apSigma M pA pB θ t) -
      (apSigma M pA pB θ' u - apSigma M pA pB θ u) =
        ∫ s in u..t, (dxA + ((effDist M θ (rivalIdx M) s) ^ (M.n - 1) -
          (effDist M θ' (rivalIdx M) s) ^ (M.n - 1))))
    (hdFu : 0 ≤ effDist M θ' 0 u - effDist M θ 0 u)
    (hdσu : 0 ≤ apSigma M pA pB θ' u - apSigma M pA pB θ u)
    (hdxA : 0 ≤ dxA)
    (hstrict : 0 < effDist M θ' 0 u - effDist M θ 0 u ∨
      0 < apSigma M pA pB θ' u - apSigma M pA pB θ u ∨ 0 < dxA) :
    (∀ t ∈ Icc u v, 0 ≤ effDist M θ' 0 t - effDist M θ 0 t) ∧
    (∀ t ∈ Ioc u v, 0 < apSigma M pA pB θ' t - apSigma M pA pB θ t) ∧
    effDist M θ' 0 u - effDist M θ 0 u ≤ effDist M θ' 0 v - effDist M θ 0 v := by
  let θ1 := swapVisit M hm θ'
  let θ2 := swapVisit M hm θ
  have hSR1 := isSR_swapVisit M hm pA pB hSR'
  have hSR2 := isSR_swapVisit M hm pA pB hSR
  have hdF_sw : ∀ t ≤ 1, effDist M θ2 0 t - effDist M θ1 0 t = effDist M θ' 0 t - effDist M θ 0 t := by
    intro t ht
    rw [effDist_swapVisit_zero, effDist_swapVisit_zero]
    have h1 := duopoly_effDist_sum M hm θ ht
    have h2 := duopoly_effDist_sum M hm θ' ht
    linarith
  have hdσ_sw : ∀ t, apSigma M pB pA θ2 t - apSigma M pB pA θ1 t =
      apSigma M pA pB θ' t - apSigma M pA pB θ t := fun t => by
    rw [apSigma_swapVisit, apSigma_swapVisit]; ring
  have hres := duopoly_ap_onePoolA_keep_nonneg M hm pB pA hSR1 hSR2 huv hv1
    (dxB := -dxA)
    (fun t ht => by
      rw [hdσ_sw t, hdσ_sw u, hdσ_eq t ht]
      apply intervalIntegral.integral_congr; intro s _; dsimp only
      rw [effDist_swapVisit_zero, effDist_swapVisit_zero]; ring)
    (by rw [hdF_sw u (huv.trans hv1)]; exact hdFu)
    (by rw [hdσ_sw u]; exact hdσu)
    (by linarith)
    (by rw [hdF_sw u (huv.trans hv1), hdσ_sw u]; rcases hstrict with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by linarith)))
  refine ⟨fun t ht => by rw [← hdF_sw t (ht.2.trans hv1)]; exact hres.1 t ht,
          fun t ht => by rw [← hdσ_sw t]; exact hres.2.1 t ht,
          by rw [← hdF_sw u (huv.trans hv1), ← hdF_sw v hv1]; exact hres.2.2⟩

/-- Mirror of `duopoly_ap_onePoolA_neg_after_zero` when seller B is SPA and seller A has constant
allocation diff `dxA ≤ 0`. -/
lemma duopoly_ap_onePoolB_neg_after_zero (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v dxA : ℝ} (huv : u ≤ v) (hv1 : v ≤ 1)
    (halloc_eq : ∀ t ∈ Ioo u v,
      (alloc M (apMech pA) (effDist M θ' 0) t - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) t) -
      (alloc M (apMech pA) (effDist M θ 0) t - alloc M (apMech pB) (effDist M θ (rivalIdx M)) t) =
        dxA + ((effDist M θ (rivalIdx M) t) ^ (M.n - 1) -
          (effDist M θ' (rivalIdx M) t) ^ (M.n - 1)))
    (hdFu : 0 ≤ effDist M θ' 0 u - effDist M θ 0 u)
    (hdFv : effDist M θ' 0 v - effDist M θ 0 v < 0)
    (hdxA : dxA ≤ 0) :
    0 < (effDist M θ' 0 v - effDist M θ 0 v) *
        (apSigma M pA pB θ' v - apSigma M pA pB θ v) := by
  let θ1 := swapVisit M hm θ'
  let θ2 := swapVisit M hm θ
  have hSR1 := isSR_swapVisit M hm pA pB hSR'
  have hSR2 := isSR_swapVisit M hm pA pB hSR
  have hdF_sw : ∀ t ≤ 1, effDist M θ2 0 t - effDist M θ1 0 t = effDist M θ' 0 t - effDist M θ 0 t := by
    intro t ht
    rw [effDist_swapVisit_zero, effDist_swapVisit_zero]
    have h1 := duopoly_effDist_sum M hm θ ht
    have h2 := duopoly_effDist_sum M hm θ' ht
    linarith
  have hdσ_sw : ∀ t, apSigma M pB pA θ2 t - apSigma M pB pA θ1 t =
      apSigma M pA pB θ' t - apSigma M pA pB θ t := fun t => by
    rw [apSigma_swapVisit, apSigma_swapVisit]; ring
  have hres := duopoly_ap_onePoolA_neg_after_zero M hm pB pA hSR1 hSR2 huv hv1
    (dxB := -dxA)
    (fun t ht => by
      have h0 : effDist M θ2 0 = effDist M θ (rivalIdx M) := funext fun x => effDist_swapVisit_zero M hm θ x
      have h1 : effDist M θ2 (rivalIdx M) = effDist M θ 0 := funext fun x => effDist_swapVisit_rival M hm θ x
      have h2 : effDist M θ1 0 = effDist M θ' (rivalIdx M) := funext fun x => effDist_swapVisit_zero M hm θ' x
      have h3 : effDist M θ1 (rivalIdx M) = effDist M θ' 0 := funext fun x => effDist_swapVisit_rival M hm θ' x
      rw [h0, h1, h2, h3]
      have ha := halloc_eq t ht
      linarith)
    (by rw [hdF_sw u (huv.trans hv1)]; exact hdFu)
    (by rw [hdF_sw v hv1]; exact hdFv)
    (by linarith)
  rw [hdF_sw v hv1, hdσ_sw v] at hres
  exact hres

/-- If `dF` strictly decreases from `u` to `v` (`u < v ≤ 1`), then `FB' u < FB' v` and there
exist two distinct points `t₁ < t₂` in `(u, v)` with `σ' tᵢ ≤ 0 ≤ σ tᵢ`. -/
lemma duopoly_ap_drop_witness (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v : ℝ} (huv : u < v) (hv1 : v ≤ 1)
    (hdrop : effDist M θ' 0 v - effDist M θ 0 v < effDist M θ' 0 u - effDist M θ 0 u) :
    effDist M θ' (rivalIdx M) u < effDist M θ' (rivalIdx M) v ∧
    ∃ t₁ ∈ Ioo u v, ∃ t₂ ∈ Ioo u v, t₁ < t₂ ∧
      apSigma M pA pB θ' t₁ ≤ 0 ∧ 0 ≤ apSigma M pA pB θ t₁ ∧
      apSigma M pA pB θ' t₂ ≤ 0 ∧ 0 ≤ apSigma M pA pB θ t₂ := by
  have hu1 : u ≤ 1 := huv.le.trans hv1
  have hFB_inc : effDist M θ' (rivalIdx M) u < effDist M θ' (rivalIdx M) v := by
    have hsumv := duopoly_effDist_sum M hm θ' hv1
    have hsumu := duopoly_effDist_sum M hm θ' hu1
    have hle := (effDist_le_F_diff θ 0 huv.le hv1).2
    linarith
  refine ⟨hFB_inc, ?_⟩
  let E : Set ℝ := {t ∈ Ioo u v | (θ'.θ 0 t - θ.θ 0 t) * M.f t < 0 ∧
    apSigma M pA pB θ' t ≤ 0 ∧ 0 ≤ apSigma M pA pB θ t}
  have hnot_sub : ¬ E.Subsingleton := by
    intro hsub
    have hE0 : volume E = 0 := hsub.countable.measure_zero volume
    have hae_notE : ∀ᵐ t ∂volume, t ∉ E := by
      rw [ae_iff]; simpa using hE0
    have hsr1 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
        (0 < θ.θ 0 t → 0 ≤ apSigma M pA pB θ t) ∧ (θ.θ 0 t < 1 → apSigma M pA pB θ t ≤ 0) :=
      (ae_restrict_iff' measurableSet_Icc).mp (duopoly_ap_sr_ae M hm pA pB hSR)
    have hsr2 : ∀ᵐ t ∂volume, t ∈ Icc M.a 1 →
        (0 < θ'.θ 0 t → 0 ≤ apSigma M pA pB θ' t) ∧ (θ'.θ 0 t < 1 → apSigma M pA pB θ' t ≤ 0) :=
      (ae_restrict_iff' measurableSet_Icc).mp (duopoly_ap_sr_ae M hm pA pB hSR')
    have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
    have hae_nn : ∀ᵐ t ∂(volume.restrict (Ioc u v)), 0 ≤ (θ'.θ 0 t - θ.θ 0 t) * M.f t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae_notE, hsr1, hsr2, hne] with t htE h1 h2 htv hmem
      by_contra hlt; push Not at hlt
      by_cases hta : t < M.a
      · rw [M.hf_below t hta, mul_zero] at hlt; exact lt_irrefl 0 hlt
      · have htIcc : t ∈ Icc M.a 1 := ⟨le_of_not_gt hta, hmem.2.trans hv1⟩
        have hfpos : 0 < M.f t := M.hf_pos t htIcc
        have hθlt : θ'.θ 0 t < θ.θ 0 t := by nlinarith
        have hθpos : 0 < θ.θ 0 t := lt_of_le_of_lt (θ'.hnonneg 0 t) hθlt
        have hθ'lt : θ'.θ 0 t < 1 := lt_of_lt_of_le hθlt (θ.le_one 0 htIcc)
        exact htE ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 htv⟩, hlt, (h2 htIcc).2 hθ'lt, (h1 htIcc).1 hθpos⟩
    have hint_nn : 0 ≤ ∫ t in u..v, (θ'.θ 0 t - θ.θ 0 t) * M.f t := by
      rw [intervalIntegral.integral_of_le huv.le]
      exact MeasureTheory.integral_nonneg_of_ae hae_nn
    have hsub' := effDist_sub θ' 0 hu1 hv1
    have hsub0 := effDist_sub θ 0 hu1 hv1
    have hi1 := θ'.mul_f_intervalIntegrable 0 hu1 hv1
    have hi2 := θ.mul_f_intervalIntegrable 0 hu1 hv1
    have hrew : (fun t => (θ'.θ 0 t - θ.θ 0 t) * M.f t) =
        fun t => θ'.θ 0 t * M.f t - θ.θ 0 t * M.f t := funext fun t => by ring
    rw [hrew, intervalIntegral.integral_sub hi1 hi2] at hint_nn
    linarith
  have hnt : E.Nontrivial := Set.not_subsingleton_iff.mp hnot_sub
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, ha.1, b, hb.1, hlt, ha.2.2.1, ha.2.2.2, hb.2.2.1, hb.2.2.2⟩
  · exact ⟨b, hb.1, a, ha.1, hgt, hb.2.2.1, hb.2.2.2, ha.2.2.1, ha.2.2.2⟩

/-- On `[u, v] ⊆ [pA.β, pB.β]` (with `pB.r ≤ u`), seller A is SPA and seller B is in its pool,
so `σ'` is convex. If `σ' u ≤ 0` and `σ' v ≤ 0`, then `σ' ≤ 0` on `[u, v]` and `FA' v = FA' u`. -/
lemma duopoly_ap_convex_const_on_nonpos (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ' : VisitStrategy M} (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    {u v : ℝ} (hAu : pA.β ≤ u) (hrBu : pB.r ≤ u) (huv : u ≤ v) (hvB : v ≤ pB.β)
    (hσu : apSigma M pA pB θ' u ≤ 0) (hσv : apSigma M pA pB θ' v ≤ 0) :
    (∀ t ∈ Icc u v, apSigma M pA pB θ' t ≤ 0) ∧ effDist M θ' 0 v = effDist M θ' 0 u := by
  set xB' := poolAvg M.n (effDist M θ' (rivalIdx M) pB.r) (effDist M θ' (rivalIdx M) pB.β)
  have hv1 : v ≤ 1 := hvB.trans pB.hβ1
  have hσ_sub : ∀ {a b : ℝ}, u ≤ a → a ≤ b → b ≤ v →
      apSigma M pA pB θ' b - apSigma M pA pB θ' a =
        ∫ s in a..b, ((effDist M θ' 0 s) ^ (M.n - 1) - xB') := by
    intro a b hua hab hbv
    rw [apSigma_sub M pA pB θ' ((hab.trans hbv).trans hv1) (hbv.trans hv1)]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    apply MeasureTheory.integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
    change ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      alloc M (apMech pA) (effDist M θ' 0) s - alloc M (apMech pB) (effDist M θ' (rivalIdx M)) s =
        (effDist M θ' 0 s) ^ (M.n - 1) - xB'
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with s hsb hmem
    have hsA : pA.β ≤ s := hAu.trans (hua.trans hmem.1.le)
    have hsBr : pB.r < s := lt_of_le_of_lt (hrBu.trans hua) hmem.1
    have hsBβ : s < pB.β := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hsb) (hbv.trans hvB)
    rw [alloc_apMech_ge_β M pA _ hsA, alloc_apMech_in_pool M pB _ hsBr hsBβ]
  have hmono_d : ∀ {s₁ s₂ : ℝ}, u ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ v →
      (effDist M θ' 0 s₁) ^ (M.n - 1) - xB' ≤ (effDist M θ' 0 s₂) ^ (M.n - 1) - xB' := by
    intro s₁ s₂ _ h12 hs2
    have hF := vs_effDist_monotoneOn θ' 0 (h12.trans (hs2.trans hv1)) (hs2.trans hv1) h12
    linarith [pow_le_pow_left₀ (effDist_nonneg θ' 0 (h12.trans (hs2.trans hv1))) hF (M.n - 1)]
  have hσ_le : ∀ t ∈ Icc u v, apSigma M pA pB θ' t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hut
    · exact hσu
    · rcases eq_or_lt_of_le ht.2 with rfl | htv
      · exact hσv
      · have h1 := hσ_sub le_rfl hut.le ht.2
        have h2 := hσ_sub ht.1 htv.le le_rfl
        have hci : ∀ a b, u ≤ a → a ≤ b → b ≤ v →
            IntervalIntegrable (fun s => (effDist M θ' 0 s) ^ (M.n - 1) - xB') volume a b := by
          intro a b _ hab hbv
          exact (((effDist_continuousOn θ' 0).pow _).sub continuousOn_const |>.mono
            (fun _ (hs : _ ∈ Icc a b) => hs.2.trans (hbv.trans hv1))).intervalIntegrable_of_Icc hab
        have hle1 : apSigma M pA pB θ' t - apSigma M pA pB θ' u ≤
            ((effDist M θ' 0 t) ^ (M.n - 1) - xB') * (t - u) := by
          rw [h1]
          calc ∫ s in u..t, ((effDist M θ' 0 s) ^ (M.n - 1) - xB')
              ≤ ∫ _s in u..t, ((effDist M θ' 0 t) ^ (M.n - 1) - xB') :=
                intervalIntegral.integral_mono_on hut.le (hci u t le_rfl hut.le ht.2)
                  intervalIntegrable_const (fun s hs => hmono_d hs.1 hs.2 ht.2)
            _ = ((effDist M θ' 0 t) ^ (M.n - 1) - xB') * (t - u) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hle2 : ((effDist M θ' 0 t) ^ (M.n - 1) - xB') * (v - t) ≤
            apSigma M pA pB θ' v - apSigma M pA pB θ' t := by
          rw [h2]
          calc ((effDist M θ' 0 t) ^ (M.n - 1) - xB') * (v - t)
              = ∫ _s in t..v, ((effDist M θ' 0 t) ^ (M.n - 1) - xB') := by
                rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ s in t..v, ((effDist M θ' 0 s) ^ (M.n - 1) - xB') :=
                intervalIntegral.integral_mono_on htv.le intervalIntegrable_const
                  (hci t v ht.1 htv.le le_rfl) (fun s hs => hmono_d ht.1 hs.1 hs.2)
        have htu : 0 < t - u := sub_pos.mpr hut
        have hvt : 0 < v - t := sub_pos.mpr htv
        have hcomb : (apSigma M pA pB θ' t - apSigma M pA pB θ' u) * (v - t) ≤
            (apSigma M pA pB θ' v - apSigma M pA pB θ' t) * (t - u) := by
          have ha := mul_le_mul_of_nonneg_right hle1 hvt.le
          have hb := mul_le_mul_of_nonneg_right hle2 htu.le
          linarith
        nlinarith
  refine ⟨hσ_le, ?_⟩
  apply le_antisymm _ (vs_effDist_monotoneOn θ' 0 (huv.trans hv1) hv1 huv)
  by_contra hlt; push Not at hlt
  let Inc : Set ℝ := {t ∈ Icc u v | effDist M θ' 0 u < effDist M θ' 0 t}
  have hInc_ne : Inc.Nonempty := ⟨v, ⟨huv, le_rfl⟩, hlt⟩
  have hInc_bdd : BddBelow Inc := ⟨u, fun _ hx => hx.1.1⟩
  set u₀ := sInf Inc
  have hu₀_mem : u₀ ∈ Icc u v :=
    ⟨le_csInf hInc_ne fun _ hx => hx.1.1,
     csInf_le hInc_bdd ⟨⟨huv, le_rfl⟩, hlt⟩⟩
  have hFA_u₀ : effDist M θ' 0 u₀ = effDist M θ' 0 u := by
    apply le_antisymm _ (vs_effDist_monotoneOn θ' 0 (huv.trans hv1) (hu₀_mem.2.trans hv1) hu₀_mem.1)
    by_contra hgt; push Not at hgt
    rcases eq_or_lt_of_le hu₀_mem.1 with heq | hu_lt
    · rw [← heq] at hgt; exact lt_irrefl _ hgt
    · have hcont : ContinuousWithinAt (effDist M θ' 0) (Icc u u₀) u₀ :=
        ((effDist_continuousOn θ' 0).continuousWithinAt (hu₀_mem.2.trans hv1)).mono
          (fun _ ht => ht.2.trans (hu₀_mem.2.trans hv1))
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
        ((effDist M θ' 0 u₀ - effDist M θ' 0 u) / 2) (by linarith)
      set s₁ := max u (u₀ - δ / 2)
      have hs₁_lt : s₁ < u₀ := max_lt hu_lt (by linarith)
      have hd : dist s₁ u₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        linarith [le_max_right u (u₀ - δ / 2)]
      have hb := hball ⟨le_max_left _ _, hs₁_lt.le⟩ hd
      rw [Real.dist_eq] at hb
      have hgt1 : effDist M θ' 0 u < effDist M θ' 0 s₁ := by linarith [(abs_lt.mp hb).1]
      exact not_lt.mpr (csInf_le hInc_bdd ⟨⟨le_max_left _ _, hs₁_lt.le.trans hu₀_mem.2⟩, hgt1⟩) hs₁_lt
  have hu₀_lt_v : u₀ < v := lt_of_le_of_ne hu₀_mem.2 fun heq => by
    rw [heq] at hFA_u₀; linarith
  have hFA_gt_right : ∀ t ∈ Ioc u₀ v, effDist M θ' 0 u₀ < effDist M θ' 0 t := fun t ht => by
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hInc_ne ht.1
    rw [hFA_u₀]
    exact lt_of_lt_of_le hx.2 (vs_effDist_monotoneOn θ' 0 (hx.1.2.trans hv1) (ht.2.trans hv1) hxlt.le)
  have hσ_u₀_eq0 : apSigma M pA pB θ' u₀ = 0 := by
    apply le_antisymm (hσ_le u₀ hu₀_mem)
    by_contra hneg; push Not at hneg
    have hcont : ContinuousWithinAt (apSigma M pA pB θ') (Icc u₀ v) u₀ :=
      ((apSigma_continuousOn M pA pB θ').continuousWithinAt (hu₀_mem.2.trans hv1)).mono
        (fun _ ht => ht.2.trans hv1)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
      ((-apSigma M pA pB θ' u₀) / 2) (by linarith)
    set t₁ := min (u₀ + δ / 2) v
    have hu₀_t₁ : u₀ < t₁ := lt_min (by linarith) hu₀_lt_v
    have hconst := duopoly_ap_effDist_const_of_sigma_neg M hm pA pB hSR' hu₀_t₁.le
      ((min_le_right _ _).trans hv1) (fun s hs => by
        have hd : dist s u₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          have : s < u₀ + δ / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
          linarith
        have hb := hball ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩ hd
        rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2])
    have := hFA_gt_right t₁ ⟨hu₀_t₁, min_le_right _ _⟩
    linarith
  -- Now compare `FA'(u₀)^(n-1)` vs `xB'`!
  rcases le_or_gt xB' ((effDist M θ' 0 u₀) ^ (M.n - 1)) with hge | hlt'
  · have hsub := hσ_sub hu₀_mem.1 hu₀_lt_v.le le_rfl
    have hφ_cont : ContinuousOn (fun s => (effDist M θ' 0 s) ^ (M.n - 1) - xB') (Icc u₀ v) :=
      (((effDist_continuousOn θ' 0).pow _).sub continuousOn_const).mono (fun _ hs => hs.2.trans hv1)
    have hφ_nn : ∀ s ∈ Ioc u₀ v, 0 ≤ (effDist M θ' 0 s) ^ (M.n - 1) - xB' := fun s hs => by
      have := hmono_d hu₀_mem.1 hs.1.le hs.2; linarith
    have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
    have hφ_pos_v : 0 < (effDist M θ' 0 v) ^ (M.n - 1) - xB' := by
      have hlt_v := hFA_gt_right v ⟨hu₀_lt_v, le_rfl⟩
      have hplt := pow_lt_pow_left₀ hlt_v (effDist_nonneg θ' 0 (hu₀_mem.2.trans hv1)) hn1
      linarith
    have hint_pos : 0 < ∫ s in u₀..v, ((effDist M θ' 0 s) ^ (M.n - 1) - xB') :=
      intervalIntegral.integral_pos hu₀_lt_v hφ_cont hφ_nn ⟨v, ⟨hu₀_lt_v.le, le_rfl⟩, hφ_pos_v⟩
    linarith
  · have hcont : ContinuousWithinAt (fun s => (effDist M θ' 0 s) ^ (M.n - 1) - xB') (Icc u₀ v) u₀ :=
      ((((effDist_continuousOn θ' 0).pow _).sub continuousOn_const).continuousWithinAt
        (hu₀_mem.2.trans hv1)).mono (fun _ ht => ht.2.trans hv1)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
      ((xB' - (effDist M θ' 0 u₀) ^ (M.n - 1)) / 2) (by linarith)
    set t₁ := min (u₀ + δ / 2) v
    have hu₀_t₁ : u₀ < t₁ := lt_min (by linarith) hu₀_lt_v
    have hconst := duopoly_ap_effDist_const_of_sigma_neg M hm pA pB hSR' hu₀_t₁.le
      ((min_le_right _ _).trans hv1) (fun s hs => by
        have hsub := hσ_sub hu₀_mem.1 hs.1.le (hs.2.le.trans (min_le_right _ _))
        have hφ_c : ContinuousOn (fun y => xB' - (effDist M θ' 0 y) ^ (M.n - 1)) (Icc u₀ s) :=
          (continuousOn_const.sub ((effDist_continuousOn θ' 0).pow _)).mono
            (fun _ hy => hy.2.trans (hs.2.le.trans ((min_le_right _ _).trans hv1)))
        have hφ_p : ∀ y ∈ Icc u₀ s, 0 < xB' - (effDist M θ' 0 y) ^ (M.n - 1) := fun y hy => by
          have hd : dist y u₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
            have : s < u₀ + δ / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
            linarith [hy.2]
          have hb := hball ⟨hy.1, hy.2.trans (hs.2.le.trans (min_le_right _ _))⟩ hd
          rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
        have hint_pos : 0 < ∫ y in u₀..s, (xB' - (effDist M θ' 0 y) ^ (M.n - 1)) :=
          intervalIntegral.integral_pos hs.1 hφ_c (fun y hy => (hφ_p y ⟨hy.1.le, hy.2⟩).le)
            ⟨u₀, ⟨le_rfl, hs.1.le⟩, hφ_p u₀ ⟨le_rfl, hs.1.le⟩⟩
        have hneg_eq : ∫ y in u₀..s, (xB' - (effDist M θ' 0 y) ^ (M.n - 1)) =
            -(∫ y in u₀..s, ((effDist M θ' 0 y) ^ (M.n - 1) - xB')) := by
          rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
        linarith)
    have := hFA_gt_right t₁ ⟨hu₀_t₁, min_le_right _ _⟩
    linarith

/-- Below `pB.r` (when `pA.r ≤ pB.r`), seller A captures `(max pA.r M.a, pB.r)` exclusively in
every SR continuation, so `FA(v) - FA(pA.r) = M.F v - M.F pA.r` on `[pA.r, pB.r]`. -/
lemma duopoly_ap_capture_below_rB (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (_hrAB : pA.r ≤ pB.r) :
    ∀ v ∈ Icc pA.r pB.r, effDist M θ 0 v - effDist M θ 0 pA.r = M.F v - M.F pA.r := by
  intro v hv
  have hv1 : v ≤ 1 := hv.2.trans pB.hr1
  rcases le_or_gt v M.a with hva | hMa_lt_v
  · rw [effDist_const_below_a θ 0 hva, effDist_const_below_a θ 0 (hv.1.trans hva), sub_self,
        M.hF_below v hva, M.hF_below pA.r (hv.1.trans hva), sub_self]
  · set u₀ := max pA.r M.a
    have hu₀_le_v : u₀ ≤ v := max_le hv.1 hMa_lt_v.le
    have hconst_low : effDist M θ 0 u₀ = effDist M θ 0 pA.r ∧ M.F u₀ = M.F pA.r := by
      dsimp only [u₀]
      rcases le_or_gt pA.r M.a with hle | hgt
      · rw [max_eq_right hle, effDist_const_below_a θ 0 hle, M.hF_a, M.hF_below pA.r hle]; exact ⟨rfl, rfl⟩
      · rw [max_eq_left hgt.le]; exact ⟨rfl, rfl⟩
    have hpos_all : ∀ t ∈ Ioo u₀ v, 0 < apSigma M pA pB θ t := by
      intro t ht
      have ht_lt_rB : t < pB.r := lt_of_lt_of_le ht.2 hv.2
      have hsB0 : surplus M (apMech pB) (effDist M θ (rivalIdx M)) t = 0 :=
        surplus_zero_of_le_r M (apMech pB) _ (pA.hr0.trans ((le_max_left pA.r M.a).trans ht.1.le))
          (by rw [apMech_r]; exact ht_lt_rB.le)
      unfold apSigma; rw [hsB0, sub_zero]
      have hMa_lt_t : M.a < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have hrA_lt_t : pA.r < t := lt_of_le_of_lt (le_max_left _ _) ht.1
      have ht1 : t ≤ 1 := ht.2.le.trans hv1
      have hFt_pos : 0 < M.F t := by
        rw [← M.hF_a]; exact M.F_strictMonoOn ⟨le_rfl, M.ha1.le⟩ ⟨hMa_lt_t.le, ht1⟩ hMa_lt_t
      have hFA_pos : 0 < effDist M θ 0 t := lt_of_lt_of_le hFt_pos (vs_effDist_mem_Icc θ 0 ht1).1
      rcases lt_or_ge t pA.β with htβ | hβt
      · rw [surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h)
            hrA_lt_t.le htβ.le]
        have hFAβ_pos : 0 < effDist M θ 0 pA.β :=
          lt_of_lt_of_le hFA_pos (vs_effDist_monotoneOn θ 0 ht1 pA.hβ1 htβ.le)
        have hpool_pos : 0 < poolAvg M.n (effDist M θ 0 pA.r) (effDist M θ 0 pA.β) := by
          rw [poolAvg_eq_sum M.n (by have := M.hn; omega)]
          apply div_pos _ M.n_pos_real
          have hsum_ge : (effDist M θ 0 pA.β) ^ (M.n - 1) ≤
              ∑ k ∈ Finset.range M.n, (effDist M θ 0 pA.r) ^ k * (effDist M θ 0 pA.β) ^ (M.n - 1 - k) := by
            have h0 := Finset.single_le_sum (f := fun k =>
                (effDist M θ 0 pA.r) ^ k * (effDist M θ 0 pA.β) ^ (M.n - 1 - k))
              (fun k _ => mul_nonneg (pow_nonneg (effDist_nonneg θ 0 pA.hr1) _)
                (pow_nonneg (effDist_nonneg θ 0 pA.hβ1) _))
              (Finset.mem_range.mpr (by have := M.hn; omega : 0 < M.n))
            simpa using h0
          exact lt_of_lt_of_le (pow_pos hFAβ_pos _) hsum_ge
        exact mul_pos (sub_pos.mpr hrA_lt_t) hpool_pos
      · rw [surplus_apMech_ge_β M pA _ (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h)
            hβt ht1]
        have h1_nn : 0 ≤ (pA.β - pA.r) * poolAvg M.n (effDist M θ 0 pA.r) (effDist M θ 0 pA.β) :=
          mul_nonneg (sub_nonneg.mpr pA.hrβ)
            (poolAvg_nonneg M.hn (effDist_nonneg θ 0 pA.hr1) (effDist_nonneg θ 0 pA.hβ1))
        rcases eq_or_lt_of_le hβt with hβeq | hβlt
        · subst hβeq
          have hFAβ_pos : 0 < effDist M θ 0 pA.β := hFA_pos
          have hpool_pos : 0 < poolAvg M.n (effDist M θ 0 pA.r) (effDist M θ 0 pA.β) := by
            rw [poolAvg_eq_sum M.n (by have := M.hn; omega)]
            apply div_pos _ M.n_pos_real
            have h0 := Finset.single_le_sum (f := fun k =>
                (effDist M θ 0 pA.r) ^ k * (effDist M θ 0 pA.β) ^ (M.n - 1 - k))
              (fun k _ => mul_nonneg (pow_nonneg (effDist_nonneg θ 0 pA.hr1) _)
                (pow_nonneg (effDist_nonneg θ 0 pA.hβ1) _))
              (Finset.mem_range.mpr (by have := M.hn; omega : 0 < M.n))
            exact lt_of_lt_of_le (pow_pos hFAβ_pos _) (by simpa using h0)
          rw [intervalIntegral.integral_same, add_zero]
          exact mul_pos (sub_pos.mpr hrA_lt_t) hpool_pos
        · have hint_pos : 0 < ∫ s in pA.β..t, (effDist M θ 0 s) ^ (M.n - 1) :=
            intervalIntegral.integral_pos hβlt
              (((effDist_continuousOn θ 0).pow _).mono (fun _ hs => hs.2.trans ht1))
              (fun s hs => pow_nonneg (effDist_nonneg θ 0 (hs.2.trans ht1)) _)
              ⟨t, ⟨hβlt.le, le_rfl⟩, pow_pos hFA_pos _⟩
          linarith
    have hfull := duopoly_ap_effDist_full_of_sigma_pos M hm pA pB hSR hu₀_le_v hv1 hpos_all
    linarith [hconst_low.1, hconst_low.2]

/-- Case 2 helper for `duopoly_ap_endpoints_eq_of_le` (`pA.r ≤ pB.r < pA.β < pB.β`). -/
private lemma duopoly_ap_endpoints_case2 (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ₁ θ₂ : VisitStrategy M}
    (h1 : IsSR M (duopolyAPProfile M hm pA pB) θ₁)
    (h2 : IsSR M (duopolyAPProfile M hm pA pB) θ₂)
    (hrAB : pA.r ≤ pB.r) (hdisj : pB.r < pA.β) (hAB : pA.β < pB.β)
    (hdF_rB : effDist M θ₂ 0 pB.r - effDist M θ₁ 0 pB.r = effDist M θ₂ 0 pA.r - effDist M θ₁ 0 pA.r)
    (hnorm : let a₀ := effDist M θ₂ 0 pA.r - effDist M θ₁ 0 pA.r
      let aA := effDist M θ₂ 0 pA.β - effDist M θ₁ 0 pA.β
      let aB := effDist M θ₂ 0 pB.β - effDist M θ₁ 0 pB.β
      0 < a₀ ∨ (a₀ = 0 ∧ (0 < aA ∨ (aA = 0 ∧ 0 < aB)))) : False := by
  set a₀ := effDist M θ₂ 0 pA.r - effDist M θ₁ 0 pA.r
  set aA := effDist M θ₂ 0 pA.β - effDist M θ₁ 0 pA.β
  set aB := effDist M θ₂ 0 pB.β - effDist M θ₁ 0 pB.β
  have ha0_nn : 0 ≤ a₀ := by rcases hnorm with h | ⟨h, _⟩ <;> linarith
  set xA1 := poolAvg M.n (effDist M θ₁ 0 pA.r) (effDist M θ₁ 0 pA.β)
  set xA2 := poolAvg M.n (effDist M θ₂ 0 pA.r) (effDist M θ₂ 0 pA.β)
  set xB1 := poolAvg M.n (effDist M θ₁ (rivalIdx M) pB.r) (effDist M θ₁ (rivalIdx M) pB.β)
  set xB2 := poolAvg M.n (effDist M θ₂ (rivalIdx M) pB.r) (effDist M θ₂ (rivalIdx M) pB.β)
  set dxA := xA2 - xA1
  set dxB := xB2 - xB1
  have hFB_diff : ∀ v ≤ 1, effDist M θ₂ (rivalIdx M) v - effDist M θ₁ (rivalIdx M) v =
      -(effDist M θ₂ 0 v - effDist M θ₁ 0 v) := fun v hv => by
    have s1 := duopoly_effDist_sum M hm θ₁ hv
    have s2 := duopoly_effDist_sum M hm θ₂ hv
    linarith
  have hdxA_nn : 0 ≤ aA → 0 ≤ dxA := fun haA => by
    rcases eq_or_lt_of_le ha0_nn with h0eq | h0lt
    · rcases eq_or_lt_of_le haA with hAeq | hAlt
      · have e1 : effDist M θ₂ 0 pA.r = effDist M θ₁ 0 pA.r := by dsimp [a₀] at h0eq; linarith
        have e2 : effDist M θ₂ 0 pA.β = effDist M θ₁ 0 pA.β := by dsimp [aA] at hAeq; linarith
        dsimp [dxA, xA2, xA1]; rw [e1, e2, sub_self]
      · exact (sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1)
          (effDist_nonneg θ₁ 0 pA.hβ1) (by dsimp [a₀] at h0eq; linarith) (by linarith) (Or.inr (by linarith)))).le
    · exact (sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1)
        (effDist_nonneg θ₁ 0 pA.hβ1) (by linarith) (by linarith) (Or.inl (by linarith)))).le
  have hdxA_pos : 0 ≤ aA → (0 < a₀ ∨ 0 < aA) → 0 < dxA := fun haA hst =>
    sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1) (effDist_nonneg θ₁ 0 pA.hβ1)
      (by linarith) (by linarith) (hst.imp (fun h => by linarith) (fun h => by linarith)))
  have hdxB_np : 0 ≤ aB → dxB ≤ 0 := fun haB => by
    have hrB := hFB_diff pB.r pB.hr1; rw [hdF_rB] at hrB
    have hβB := hFB_diff pB.β pB.hβ1
    have hle_r : effDist M θ₂ (rivalIdx M) pB.r ≤ effDist M θ₁ (rivalIdx M) pB.r := by linarith
    have hle_β : effDist M θ₂ (rivalIdx M) pB.β ≤ effDist M θ₁ (rivalIdx M) pB.β := by
      dsimp [aB] at haB; linarith
    rcases eq_or_lt_of_le ha0_nn with h0eq | h0lt
    · rcases eq_or_lt_of_le haB with hBeq | hBlt
      · have e1 : effDist M θ₂ (rivalIdx M) pB.r = effDist M θ₁ (rivalIdx M) pB.r := by linarith
        have e2 : effDist M θ₂ (rivalIdx M) pB.β = effDist M θ₁ (rivalIdx M) pB.β := by dsimp [aB] at hBeq; linarith
        dsimp [dxB, xB2, xB1]; rw [e1, e2, sub_self]
      · have hlt_β : effDist M θ₂ (rivalIdx M) pB.β < effDist M θ₁ (rivalIdx M) pB.β := by
          dsimp [aB] at hBlt; linarith
        have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
          (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β (Or.inr hlt_β)
        dsimp [dxB, xB2, xB1]; linarith
    · have hlt_r : effDist M θ₂ (rivalIdx M) pB.r < effDist M θ₁ (rivalIdx M) pB.r := by linarith
      have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
        (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β (Or.inl hlt_r)
      dsimp [dxB, xB2, xB1]; linarith
  have hdxB_neg : 0 ≤ aB → (0 < a₀ ∨ 0 < aB) → dxB < 0 := fun haB hst => by
    have hrB := hFB_diff pB.r pB.hr1; rw [hdF_rB] at hrB
    have hβB := hFB_diff pB.β pB.hβ1
    have hle_r : effDist M θ₂ (rivalIdx M) pB.r ≤ effDist M θ₁ (rivalIdx M) pB.r := by linarith
    have hle_β : effDist M θ₂ (rivalIdx M) pB.β ≤ effDist M θ₁ (rivalIdx M) pB.β := by
      dsimp [aB] at haB; linarith
    have hst' : effDist M θ₂ (rivalIdx M) pB.r < effDist M θ₁ (rivalIdx M) pB.r ∨
        effDist M θ₂ (rivalIdx M) pB.β < effDist M θ₁ (rivalIdx M) pB.β :=
      hst.imp (fun h => by linarith) (fun h => by dsimp [aB] at h; linarith)
    have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
      (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β hst'
    dsimp [dxB, xB2, xB1]; linarith
  have hσ_in_ov : ∀ {θ : VisitStrategy M} (t : ℝ), pB.r ≤ t → t ≤ min pA.β pB.β →
      apSigma M pA pB θ t =
        (t - pA.r) * poolAvg M.n (effDist M θ 0 pA.r) (effDist M θ 0 pA.β) -
        (t - pB.r) * poolAvg M.n (effDist M θ (rivalIdx M) pB.r) (effDist M θ (rivalIdx M) pB.β) := by
    intro θ t ht1 ht2
    unfold apSigma
    rw [surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h)
          (hrAB.trans ht1) (ht2.trans (min_le_left _ _)),
        surplus_apMech_in_pool M pB _ (vs_effDist_monotoneOn θ (rivalIdx M))
          (fun _ h => effDist_nonneg θ (rivalIdx M) h) ht1 (ht2.trans (min_le_right _ _))]
  have hdσ_in_ov : ∀ t, pB.r ≤ t → t ≤ min pA.β pB.β →
      apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t =
        (pB.r - pA.r) * dxA + (t - pB.r) * (dxA - dxB) := fun t ht1 ht2 => by
    rw [hσ_in_ov t ht1 ht2, hσ_in_ov t ht1 ht2]; dsimp [dxA, dxB, xA1, xA2, xB1, xB2]; ring
  have hβmin : min pA.β pB.β = pA.β := min_eq_left hAB.le
  have hβmax : max pA.β pB.β = pB.β := max_eq_right hAB.le
  have hpsi_top := duopoly_ap_psi_top_le_zero M hm pA pB h1 h2
  rw [hβmax] at hpsi_top
  have hdσ_onePoolA : ∀ t ∈ Icc pA.β pB.β,
      (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
      (apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β) =
        ∫ s in pA.β..t, (((effDist M θ₂ 0 s) ^ (M.n - 1) - (effDist M θ₁ 0 s) ^ (M.n - 1)) - dxB) := by
    intro t ht
    have hs1 := apSigma_sub M pA pB θ₁ pA.hβ1 (ht.2.trans pB.hβ1)
    have hs2 := apSigma_sub M pA pB θ₂ pA.hβ1 (ht.2.trans pB.hβ1)
    have hi1 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₁ 0) (vs_effDist_monotoneOn θ₁ 0)
      (fun _ h => effDist_nonneg θ₁ 0 h) pA.hβ1 (ht.2.trans pB.hβ1)).sub
      (alloc_intervalIntegrable M (apMech pB) (effDist M θ₁ (rivalIdx M))
        (vs_effDist_monotoneOn θ₁ (rivalIdx M)) (fun _ h => effDist_nonneg θ₁ (rivalIdx M) h)
        pA.hβ1 (ht.2.trans pB.hβ1))
    have hi2 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₂ 0) (vs_effDist_monotoneOn θ₂ 0)
      (fun _ h => effDist_nonneg θ₂ 0 h) pA.hβ1 (ht.2.trans pB.hβ1)).sub
      (alloc_intervalIntegrable M (apMech pB) (effDist M θ₂ (rivalIdx M))
        (vs_effDist_monotoneOn θ₂ (rivalIdx M)) (fun _ h => effDist_nonneg θ₂ (rivalIdx M) h)
        pA.hβ1 (ht.2.trans pB.hβ1))
    have hsub : (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
        (apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β) =
        ∫ s in pA.β..t,
          ((alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
           (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s)) := by
      rw [intervalIntegral.integral_sub hi2 hi1]; linarith
    rw [hsub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply MeasureTheory.integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
    change ∀ᵐ s ∂(volume.restrict (Ioc pA.β t)),
      (alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
      (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s) =
        ((effDist M θ₂ 0 s) ^ (M.n - 1) - (effDist M θ₁ 0 s) ^ (M.n - 1)) - dxB
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with s hst hmem
    have hsBr : pB.r < s := lt_trans hdisj hmem.1
    have hsBβ : s < pB.β := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hst) ht.2
    rw [alloc_apMech_ge_β M pA _ hmem.1.le, alloc_apMech_ge_β M pA _ hmem.1.le,
        alloc_apMech_in_pool M pB _ hsBr hsBβ, alloc_apMech_in_pool M pB _ hsBr hsBβ]
    dsimp [dxB, xB2, xB1]; ring
  have hdσ_βA := hdσ_in_ov pA.β hdisj.le (by rw [hβmin])
  rcases le_or_gt 0 aA with haA_nn | haA_neg
  · rcases le_or_gt 0 aB with haB_nn | haB_neg
    · have hdxA0 : 0 ≤ dxA := hdxA_nn haA_nn
      have hdxB0 : dxB ≤ 0 := hdxB_np haB_nn
      have hst : 0 < a₀ ∨ 0 < aA ∨ 0 < aB := by
        rcases hnorm with h | ⟨_, hA | ⟨_, hB⟩⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl hA)
        · exact Or.inr (Or.inr hB)
      have hdiff_pos : 0 < dxA - dxB := by
        rcases hst with h0 | hA | hB
        · linarith [hdxA_pos haA_nn (Or.inl h0), hdxB_neg haB_nn (Or.inl h0)]
        · linarith [hdxA_pos haA_nn (Or.inr hA)]
        · linarith [hdxB_neg haB_nn (Or.inr hB)]
      have hdσ_βA_pos : 0 < apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β := by
        rw [hdσ_βA]
        have h1' := mul_nonneg (sub_nonneg.mpr hrAB) hdxA0
        have h2' := mul_pos (sub_pos.mpr hdisj) hdiff_pos
        linarith
      have haA_ge_a0 : a₀ ≤ aA := by
        have hmono := duopoly_ap_dF_mono_of_dsigma_pos M hm pA pB h1 h2 hdisj.le pA.hβ1
          (fun t ht => by
            rw [hdσ_in_ov t ht.1.le (by rw [hβmin]; exact ht.2.le)]
            have h1' := mul_nonneg (sub_nonneg.mpr hrAB) hdxA0
            have h2' := mul_pos (sub_pos.mpr ht.1) hdiff_pos
            linarith)
        rw [hdF_rB] at hmono; exact hmono
      have hkeep := duopoly_ap_onePoolA_keep_nonneg M hm pA pB h1 h2 hAB.le pB.hβ1 hdσ_onePoolA
        haA_nn hdσ_βA_pos.le hdxB0 (Or.inr (Or.inl hdσ_βA_pos))
      have hdσ_B_pos : 0 < apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β :=
        hkeep.2.1 pB.β ⟨hAB, le_rfl⟩
      have haB_pos : 0 < aB := by
        rcases hst with h0 | hA | hB
        · exact lt_of_lt_of_le (lt_of_lt_of_le h0 haA_ge_a0) hkeep.2.2
        · exact lt_of_lt_of_le hA hkeep.2.2
        · exact hB
      have hψ_pos : 0 < aB * (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) :=
        mul_pos haB_pos hdσ_B_pos
      dsimp [aB] at hψ_pos; linarith [hpsi_top.1]
    · have h0A_pos : 0 < a₀ ∨ 0 < aA := by
        rcases hnorm with h | ⟨_, hA | ⟨_, hB⟩⟩
        · exact Or.inl h
        · exact Or.inr hA
        · linarith
      have hdxA_pos' : 0 < dxA := hdxA_pos haA_nn h0A_pos
      rcases le_or_gt dxB 0 with hdxB_le | hdxB_pos'
      · have hdσ_βA_pos : 0 < apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β := by
          rw [hdσ_βA]
          have h1' := mul_nonneg (sub_nonneg.mpr hrAB) hdxA_pos'.le
          have h2' := mul_pos (sub_pos.mpr hdisj) (by linarith : 0 < dxA - dxB)
          linarith
        have hkeep := duopoly_ap_onePoolA_keep_nonneg M hm pA pB h1 h2 hAB.le pB.hβ1 hdσ_onePoolA
          haA_nn hdσ_βA_pos.le hdxB_le (Or.inr (Or.inl hdσ_βA_pos))
        have := hkeep.2.2; dsimp [aA, aB] at haA_nn haB_neg; linarith
      · have hψ_pos := duopoly_ap_onePoolA_neg_after_zero M hm pA pB h1 h2 hAB.le pB.hβ1
          (fun t ht => by
            rw [alloc_apMech_ge_β M pA _ ht.1.le, alloc_apMech_ge_β M pA _ ht.1.le,
                alloc_apMech_in_pool M pB _ (lt_trans hdisj ht.1) ht.2,
                alloc_apMech_in_pool M pB _ (lt_trans hdisj ht.1) ht.2]
            dsimp [dxB, xB2, xB1]; ring)
          haA_nn haB_neg hdxB_pos'.le
        linarith [hpsi_top.1]
  · have ha0_pos : 0 < a₀ := by
      rcases hnorm with h | ⟨_, hA | ⟨hA, _⟩⟩ <;> linarith
    obtain ⟨_, t₁, ht₁, t₂, ht₂, ht₁₂, hσ2_t₁, hσ1_t₁, hσ2_t₂, hσ1_t₂⟩ :=
      duopoly_ap_drop_witness M hm pA pB h1 h2 hdisj pA.hβ1 (by rw [hdF_rB]; linarith)
    have hdσ_t₁ : apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁ ≤ 0 := by linarith
    have hdσ_t₁_eq := hdσ_in_ov t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)
    have hdxB_neg' : dxB < 0 := by
      by_contra hge; push Not at hge
      have hdσ_βA_le : apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hdiff_eq : (apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β) -
            (apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁) = (pA.β - t₁) * (dxA - dxB) := by
          rw [hdσ_βA, hdσ_t₁_eq]; ring
        have hslope : 0 < dxA - dxB := pos_of_mul_pos_right (by linarith) (sub_pos.mpr ht₁.2).le
        have hdxA_pos' : 0 < dxA := by linarith
        have h1' := mul_nonneg (sub_nonneg.mpr hrAB) hdxA_pos'.le
        have h2' := mul_pos (sub_pos.mpr ht₁.1) hslope
        linarith
      have hkeep := duopoly_ap_onePoolA_keep_nonneg M hm pA pB h2 h1 hAB.le pB.hβ1
        (dxB := -dxB)
        (fun t ht => by
          have h := hdσ_onePoolA t ht
          have hneg : ∫ s in pA.β..t, (((effDist M θ₁ 0 s) ^ (M.n - 1) - (effDist M θ₂ 0 s) ^ (M.n - 1)) - -dxB) =
              -(∫ s in pA.β..t, (((effDist M θ₂ 0 s) ^ (M.n - 1) - (effDist M θ₁ 0 s) ^ (M.n - 1)) - dxB)) := by
            rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
          linarith)
        (by dsimp [aA] at haA_neg; linarith) (by linarith) (by linarith)
        (Or.inl (by dsimp [aA] at haA_neg; linarith))
      have hB_pos : 0 < effDist M θ₁ 0 pB.β - effDist M θ₂ 0 pB.β :=
        lt_of_lt_of_le (by dsimp [aA] at haA_neg; linarith) hkeep.2.2
      have hdσ_B_pos : 0 < apSigma M pA pB θ₁ pB.β - apSigma M pA pB θ₂ pB.β :=
        hkeep.2.1 pB.β ⟨hAB, le_rfl⟩
      have hψ_pos : 0 < (effDist M θ₂ 0 pB.β - effDist M θ₁ 0 pB.β) *
          (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith [hpsi_top.1]
    have hdxA_neg' : dxA < 0 := by
      by_contra hge; push Not at hge
      have h1' := mul_nonneg (sub_nonneg.mpr hrAB) hge
      have h2' := mul_pos (sub_pos.mpr ht₁.1) (by linarith : 0 < dxA - dxB)
      have : 0 < apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁ := by rw [hdσ_t₁_eq]; linarith
      linarith
    have hxA2_pos : 0 < xA2 := by
      have hF2r_pos : 0 < effDist M θ₂ 0 pA.r :=
        lt_of_le_of_lt (effDist_nonneg θ₁ 0 pA.hr1) (by dsimp [a₀] at ha0_pos; linarith)
      have hge := (vs_poolAvg_bounds M.hn hF2r_pos.le
        (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ)).1
      exact lt_of_lt_of_le (pow_pos hF2r_pos _) hge
    have hxA1_gt : xA2 < xA1 := by dsimp [dxA] at hdxA_neg'; linarith
    have hxA1_pos : 0 < xA1 := lt_trans hxA2_pos hxA1_gt
    have hrat_slope : (xB1 - xA1) / xA1 ≤ (xB2 - xA2) / xA2 := by
      have hσ2_t₁_eq := hσ_in_ov (θ := θ₂) t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)
      have hσ1_t₂_eq := hσ_in_ov (θ := θ₁) t₂ ht₂.1.le (by rw [hβmin]; exact ht₂.2.le)
      have h1_le : (xB1 - xA1) / xA1 ≤ (pB.r - pA.r) / (t₂ - pB.r) := by
        rw [div_le_div_iff₀ hxA1_pos (sub_pos.mpr ht₂.1)]
        dsimp [xA1, xB1]; linarith
      have h2_ge : (pB.r - pA.r) / (t₁ - pB.r) ≤ (xB2 - xA2) / xA2 := by
        rw [div_le_div_iff₀ (sub_pos.mpr ht₁.1) hxA2_pos]
        dsimp [xA2, xB2]; linarith
      have hmid : (pB.r - pA.r) / (t₂ - pB.r) ≤ (pB.r - pA.r) / (t₁ - pB.r) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hrAB) (sub_pos.mpr ht₁.1) (by linarith)
      linarith
    have hσ2_βA_le : apSigma M pA pB θ₂ pA.β ≤ 0 := by
      have hσ2_t₁_eq := hσ_in_ov (θ := θ₂) t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)
      have hσ2_βA_eq := hσ_in_ov (θ := θ₂) pA.β hdisj.le (by rw [hβmin])
      have hxA2_le_xB2 : xA2 ≤ xB2 := by
        have h1' : (pB.r - pA.r) * xA2 + (t₁ - pB.r) * (xA2 - xB2) ≤ 0 := by dsimp [xA2, xB2]; linarith
        have hnn : 0 ≤ (pB.r - pA.r) * xA2 := mul_nonneg (sub_nonneg.mpr hrAB) hxA2_pos.le
        by_contra hgt; push Not at hgt
        have hpos := mul_pos (sub_pos.mpr ht₁.1) (sub_pos.mpr hgt)
        linarith
      have heq : apSigma M pA pB θ₂ pA.β = apSigma M pA pB θ₂ t₁ + (pA.β - t₁) * (xA2 - xB2) := by
        rw [hσ2_βA_eq, hσ2_t₁_eq]; dsimp [xA2, xB2]; ring
      have hnp : (pA.β - t₁) * (xA2 - xB2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht₁.2).le (by linarith)
      linarith
    have hσ_rat_βA : apSigma M pA pB θ₂ pA.β / xA2 ≤ apSigma M pA pB θ₁ pA.β / xA1 := by
      have h1' : apSigma M pA pB θ₁ pA.β / xA1 =
          (pB.r - pA.r) - (pA.β - pB.r) * ((xB1 - xA1) / xA1) := by
        rw [hσ_in_ov (θ := θ₁) pA.β hdisj.le (by rw [hβmin])]
        change ((pA.β - pA.r) * xA1 - (pA.β - pB.r) * xB1) / xA1 = _
        field_simp [hxA1_pos.ne']; ring
      have h2' : apSigma M pA pB θ₂ pA.β / xA2 =
          (pB.r - pA.r) - (pA.β - pB.r) * ((xB2 - xA2) / xA2) := by
        rw [hσ_in_ov (θ := θ₂) pA.β hdisj.le (by rw [hβmin])]
        change ((pA.β - pA.r) * xA2 - (pA.β - pB.r) * xB2) / xA2 = _
        field_simp [hxA2_pos.ne']; ring
      rw [h1', h2']
      have := mul_le_mul_of_nonneg_left hrat_slope (sub_pos.mpr hdisj).le
      linarith
    have hy_lt : effDist M θ₁ 0 pA.r < effDist M θ₂ 0 pA.r := by dsimp [a₀] at ha0_pos; linarith
    have hz_lt : effDist M θ₂ 0 pA.β < effDist M θ₁ 0 pA.β := by dsimp [aA] at haA_neg; linarith
    have hG1 := duopoly_poolAvg_div_pow_strictMono M.hn (effDist_nonneg θ₁ 0 pA.hr1)
      hy_lt (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ) hz_lt
    have hFA2_pos : 0 < effDist M θ₂ 0 pA.β :=
      lt_of_lt_of_le (lt_of_le_of_lt (effDist_nonneg θ₁ 0 pA.hr1) hy_lt)
        (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ)
    have hFA1_pos : 0 < effDist M θ₁ 0 pA.β := lt_trans hFA2_pos hz_lt
    have hG1_inv : (effDist M θ₂ 0 pA.β) ^ (M.n - 1) / xA2 <
        (effDist M θ₁ 0 pA.β) ^ (M.n - 1) / xA1 := by
      rw [div_lt_div_iff₀ hxA2_pos hxA1_pos]
      rw [div_lt_div_iff₀ (pow_pos hFA1_pos _) (pow_pos hFA2_pos _)] at hG1
      linarith
    have hxB_rat : xB1 / xA1 ≤ xB2 / xA2 := by
      have h1' : (xB1 - xA1) / xA1 = xB1 / xA1 - 1 := by field_simp [hxA1_pos.ne']
      have h2' : (xB2 - xA2) / xA2 = xB2 / xA2 - 1 := by field_simp [hxA2_pos.ne']
      linarith
    have hstagger : ((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) / xA2 <
        ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1 := by
      rw [sub_div, sub_div]; linarith
    have hσ_poolB_sub : ∀ {θ : VisitStrategy M} {a b : ℝ}, pA.β ≤ a → a ≤ b → b ≤ pB.β →
        apSigma M pA pB θ b - apSigma M pA pB θ a =
          ∫ s in a..b, ((effDist M θ 0 s) ^ (M.n - 1) -
            poolAvg M.n (effDist M θ (rivalIdx M) pB.r) (effDist M θ (rivalIdx M) pB.β)) := by
      intro θ a b hAa hab hbB
      rw [apSigma_sub M pA pB θ ((hab.trans hbB).trans pB.hβ1) (hbB.trans pB.hβ1),
          intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      apply MeasureTheory.integral_congr_ae
      have hne : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
      change ∀ᵐ s ∂(volume.restrict (Ioc a b)),
        alloc M (apMech pA) (effDist M θ 0) s - alloc M (apMech pB) (effDist M θ (rivalIdx M)) s =
          (effDist M θ 0 s) ^ (M.n - 1) -
            poolAvg M.n (effDist M θ (rivalIdx M) pB.r) (effDist M θ (rivalIdx M) pB.β)
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with s hsb hmem
      rw [alloc_apMech_ge_β M pA _ (hAa.trans hmem.1.le),
          alloc_apMech_in_pool M pB _ (lt_of_lt_of_le hdisj (hAa.trans hmem.1.le))
            (lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hsb) hbB)]
    rcases lt_or_ge 0 (apSigma M pA pB θ₂ pB.β) with hσ2_B_pos | hσ2_B_le
    · let S : Set ℝ := {t ∈ Icc pA.β pB.β | apSigma M pA pB θ₂ t ≤ 0}
      have hS_ne : S.Nonempty := ⟨pA.β, ⟨le_rfl, hAB.le⟩, hσ2_βA_le⟩
      have hS_bdd : BddAbove S := ⟨pB.β, fun _ hx => hx.1.2⟩
      have hS_closed : IsClosed S := by
        have hcont : ContinuousOn (apSigma M pA pB θ₂) (Icc pA.β pB.β) :=
          (apSigma_continuousOn M pA pB θ₂).mono (fun _ ht => ht.2.trans pB.hβ1)
        have hSeq : S = Icc pA.β pB.β ∩ (apSigma M pA pB θ₂) ⁻¹' Iic 0 := by ext x; simp [S]
        rw [hSeq]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set d2 := sSup S
      have hd2_mem : d2 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hd2_lt_B : d2 < pB.β := lt_of_le_of_ne hd2_mem.1.2 fun heq => by
        have := hd2_mem.2; rw [heq] at this; linarith
      have hσ2_pos_right : ∀ t ∈ Ioc d2 pB.β, 0 < apSigma M pA pB θ₂ t := fun t ht => by
        by_contra hle; push Not at hle
        exact not_lt.mpr (le_csSup hS_bdd ⟨⟨hd2_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) ht.1
      have hσ2_d2_eq0 : apSigma M pA pB θ₂ d2 = 0 := by
        apply le_antisymm hd2_mem.2
        have : NeBot (𝓝[Ioc d2 pB.β] d2) := left_nhdsWithin_Ioc_neBot hd2_lt_B
        have hcont : ContinuousWithinAt (apSigma M pA pB θ₂) (Ioc d2 pB.β) d2 :=
          ((apSigma_continuousOn M pA pB θ₂).continuousWithinAt (hd2_mem.1.2.trans pB.hβ1)).mono
            (fun _ ht => ht.2.trans pB.hβ1)
        exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => (hσ2_pos_right t ht).le)
      have hconv := duopoly_ap_convex_const_on_nonpos M hm pA pB h2 le_rfl hdisj.le
        hd2_mem.1.1 hd2_mem.1.2 hσ2_βA_le hσ2_d2_eq0.le
      have hFA2_d2 : effDist M θ₂ 0 d2 = effDist M θ₂ 0 pA.β := hconv.2
      have hFA2_const_d2 : ∀ t ∈ Icc pA.β d2, effDist M θ₂ 0 t = effDist M θ₂ 0 pA.β := fun t ht => by
        apply le_antisymm
        · rw [← hFA2_d2]
          exact vs_effDist_monotoneOn θ₂ 0 (ht.2.trans (hd2_mem.1.2.trans pB.hβ1))
            (hd2_mem.1.2.trans pB.hβ1) ht.2
        · exact vs_effDist_monotoneOn θ₂ 0 pA.hβ1 (ht.2.trans (hd2_mem.1.2.trans pB.hβ1)) ht.1
      have hdiff2_nn : 0 ≤ (effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2 := by
        by_contra hlt; push Not at hlt
        have hcont : ContinuousWithinAt (fun s => (effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) (Icc d2 pB.β) d2 :=
          ((((effDist_continuousOn θ₂ 0).pow _).sub continuousOn_const).continuousWithinAt
            (hd2_mem.1.2.trans pB.hβ1)).mono (fun _ ht => ht.2.trans pB.hβ1)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
          ((xB2 - (effDist M θ₂ 0 pA.β) ^ (M.n - 1)) / 2) (by linarith)
        set t₃ := min (d2 + δ / 2) pB.β
        have hd2_t₃ : d2 < t₃ := lt_min (by linarith) hd2_lt_B
        have hsub := hσ_poolB_sub (θ := θ₂) hd2_mem.1.1 hd2_t₃.le (min_le_right _ _)
        have hneg_int : ∫ s in d2..t₃, ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) ≤ 0 := by
          have hnn : 0 ≤ ∫ s in d2..t₃, -((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) := by
            apply intervalIntegral.integral_nonneg hd2_t₃.le
            intro s hs
            have hd : dist s d2 < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
              linarith [hs.2.trans (min_le_left _ _)]
            have hb := hball ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ hd
            rw [Real.dist_eq, hFA2_d2] at hb; linarith [(abs_lt.mp hb).2]
          rw [intervalIntegral.integral_neg] at hnn; linarith
        have hpos_t₃ := hσ2_pos_right t₃ ⟨hd2_t₃, min_le_right _ _⟩
        dsimp [xB2] at hneg_int; linarith
      have hdiff_lt : (effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2 <
          (effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1 := by
        have h1' : 0 < ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1 :=
          lt_of_le_of_lt (div_nonneg hdiff2_nn hxA2_pos.le) hstagger
        have h2' : 0 < (effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1 := by
          have := mul_pos h1' hxA1_pos; rwa [div_mul_cancel₀ _ hxA1_pos.ne'] at this
        have h3 : (effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2 <
            (xA2 / xA1) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) := by
          have := mul_lt_mul_of_pos_right hstagger hxA2_pos
          rw [div_mul_cancel₀ _ hxA2_pos.ne'] at this
          linarith [show ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1 * xA2 =
            (xA2 / xA1) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) by ring]
        have hrat_lt1 : xA2 / xA1 < 1 := (div_lt_one hxA1_pos).mpr hxA1_gt
        have h4 : (xA2 / xA1) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) <
            1 * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) :=
          mul_lt_mul_of_pos_right hrat_lt1 h2'
        linarith
      have hσ1_d2_nn : 0 ≤ apSigma M pA pB θ₁ d2 := by
        have hsub2 := hσ_poolB_sub (θ := θ₂) le_rfl hd2_mem.1.1 hd2_mem.1.2
        have hsub1 := hσ_poolB_sub (θ := θ₁) le_rfl hd2_mem.1.1 hd2_mem.1.2
        have hint2 : ∫ s in pA.β..d2, ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) =
            (d2 - pA.β) * ((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) := by
          have hc : ∀ s ∈ uIcc pA.β d2,
              (effDist M θ₂ 0 s) ^ (M.n - 1) - xB2 = (effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2 := by
            intro s hs; rw [uIcc_of_le hd2_mem.1.1] at hs; rw [hFA2_const_d2 s hs]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
        have hint1 : (d2 - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) ≤
            ∫ s in pA.β..d2, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) := by
          calc (d2 - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1)
              = ∫ _s in pA.β..d2, ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ s in pA.β..d2, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) :=
                intervalIntegral.integral_mono_on hd2_mem.1.1 intervalIntegrable_const
                  ((((effDist_continuousOn θ₁ 0).pow _).sub continuousOn_const).mono
                    (fun _ (hs : _ ∈ Icc pA.β d2) => hs.2.trans (hd2_mem.1.2.trans pB.hβ1))
                    |>.intervalIntegrable_of_Icc hd2_mem.1.1)
                  (fun s hs => by
                    have hFm := vs_effDist_monotoneOn θ₁ 0 pA.hβ1 (hs.2.trans (hd2_mem.1.2.trans pB.hβ1)) hs.1
                    exact sub_le_sub_right (pow_le_pow_left₀ (effDist_nonneg θ₁ 0 pA.hβ1) hFm (M.n - 1)) xB1)
        have h0_eq : apSigma M pA pB θ₂ pA.β / xA2 +
            (d2 - pA.β) * (((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) / xA2) = 0 := by
          have h := hsub2; dsimp [xB2] at hint2; rw [hint2, hσ2_d2_eq0] at h
          have heq : apSigma M pA pB θ₂ pA.β + (d2 - pA.β) * ((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) = 0 := by
            linarith
          have := congr_arg (· / xA2) heq
          simpa [add_div, mul_div_assoc] using this
        have h1_ge : 0 ≤ apSigma M pA pB θ₁ d2 / xA1 := by
          have hdiv1 : apSigma M pA pB θ₁ pA.β / xA1 +
              (d2 - pA.β) * (((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1) ≤
              apSigma M pA pB θ₁ d2 / xA1 := by
            have hle : apSigma M pA pB θ₁ pA.β + (d2 - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) ≤
                apSigma M pA pB θ₁ d2 := by dsimp [xB1] at hint1; linarith
            have := div_le_div_of_nonneg_right hle hxA1_pos.le
            simpa [add_div, mul_div_assoc] using this
          have hstep : 0 ≤ apSigma M pA pB θ₁ pA.β / xA1 +
              (d2 - pA.β) * (((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1) := by
            have hmul_le := mul_le_mul_of_nonneg_left hstagger.le (sub_nonneg.mpr hd2_mem.1.1)
            linarith
          linarith
        have := mul_nonneg h1_ge hxA1_pos.le
        rwa [div_mul_cancel₀ _ hxA1_pos.ne'] at this
      have hσ1_pos_right : ∀ t ∈ Ioc d2 pB.β, 0 < apSigma M pA pB θ₁ t := by
        intro t ht
        have hsub1 := hσ_poolB_sub (θ := θ₁) hd2_mem.1.1 ht.1.le ht.2
        have hpos_int : 0 < ∫ s in d2..t, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) := by
          have hge : (t - d2) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) ≤
              ∫ s in d2..t, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) := by
            calc (t - d2) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1)
                = ∫ _s in d2..t, ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
              _ ≤ ∫ s in d2..t, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) :=
                  intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const
                    ((((effDist_continuousOn θ₁ 0).pow _).sub continuousOn_const).mono
                      (fun _ (hs : _ ∈ Icc d2 t) => hs.2.trans (ht.2.trans pB.hβ1))
                      |>.intervalIntegrable_of_Icc ht.1.le)
                    (fun s hs => by
                      have hFm := vs_effDist_monotoneOn θ₁ 0 pA.hβ1
                        (hs.2.trans (ht.2.trans pB.hβ1)) (hd2_mem.1.1.trans hs.1)
                      exact sub_le_sub_right (pow_le_pow_left₀ (effDist_nonneg θ₁ 0 pA.hβ1) hFm (M.n - 1)) xB1)
          have hpos1 : 0 < (effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1 := by linarith
          have hprod := mul_pos (sub_pos.mpr ht.1) hpos1
          linarith
        dsimp [xB1] at hpos_int; linarith
      have hFA1_full : ∀ t ∈ Icc d2 pB.β, effDist M θ₁ 0 t = effDist M θ₁ 0 d2 + (M.F t - M.F d2) :=
        fun t ht => by
          have h := duopoly_ap_effDist_full_of_sigma_pos M hm pA pB h1 ht.1 (ht.2.trans pB.hβ1)
            (fun s hs => hσ1_pos_right s ⟨hs.1, hs.2.le.trans ht.2⟩)
          linarith
      have hFA2_full : ∀ t ∈ Icc d2 pB.β, effDist M θ₂ 0 t = effDist M θ₂ 0 d2 + (M.F t - M.F d2) :=
        fun t ht => by
          have h := duopoly_ap_effDist_full_of_sigma_pos M hm pA pB h2 ht.1 (ht.2.trans pB.hβ1)
            (fun s hs => hσ2_pos_right s ⟨hs.1, hs.2.le.trans ht.2⟩)
          linarith
      have hFA2_lt_FA1_d2 : effDist M θ₂ 0 d2 < effDist M θ₁ 0 d2 := by
        rw [hFA2_d2]
        exact lt_of_lt_of_le hz_lt
          (vs_effDist_monotoneOn θ₁ 0 pA.hβ1 (hd2_mem.1.2.trans pB.hβ1) hd2_mem.1.1)
      have haB_neg : aB < 0 := by
        have h1' := hFA1_full pB.β ⟨hd2_lt_B.le, le_rfl⟩
        have h2' := hFA2_full pB.β ⟨hd2_lt_B.le, le_rfl⟩
        dsimp [aB]; linarith
      have hdσ_B_neg : apSigma M pA pB θ₂ pB.β < apSigma M pA pB θ₁ pB.β := by
        have hsub1 := hσ_poolB_sub (θ := θ₁) hd2_mem.1.1 hd2_lt_B.le le_rfl
        have hsub2 := hσ_poolB_sub (θ := θ₂) hd2_mem.1.1 hd2_lt_B.le le_rfl
        have hpos_int : 0 < ∫ s in d2..pB.β,
            (((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) - ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2)) := by
          have hcont : ContinuousOn (fun s =>
              ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) - ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2))
              (Icc d2 pB.β) :=
            ((((effDist_continuousOn θ₁ 0).pow _).sub continuousOn_const).sub
             (((effDist_continuousOn θ₂ 0).pow _).sub continuousOn_const)).mono
              (fun _ hs => hs.2.trans pB.hβ1)
          have hpos_all : ∀ s ∈ Icc d2 pB.β,
              0 < ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) - ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) := by
            intro s hs
            have hFm : 0 ≤ M.F s - M.F d2 :=
              sub_nonneg.mpr (M.F_monotoneOn_Iic (hd2_mem.1.2.trans pB.hβ1) (hs.2.trans pB.hβ1) hs.1)
            have hshift := pow_diff_mono_shift M.hn (effDist_nonneg θ₂ 0 (hd2_mem.1.2.trans pB.hβ1))
              hFA2_lt_FA1_d2.le hFm le_rfl
            rw [← hFA1_full s hs, ← hFA2_full s hs] at hshift
            have hpow_d2 : (effDist M θ₁ 0 pA.β) ^ (M.n - 1) ≤ (effDist M θ₁ 0 d2) ^ (M.n - 1) :=
              pow_le_pow_left₀ (effDist_nonneg θ₁ 0 pA.hβ1)
                (vs_effDist_monotoneOn θ₁ 0 pA.hβ1 (hd2_mem.1.2.trans pB.hβ1) hd2_mem.1.1) _
            rw [hFA2_d2] at hshift
            linarith
          exact intervalIntegral.integral_pos hd2_lt_B hcont
            (fun s hs => (hpos_all s ⟨hs.1.le, hs.2⟩).le)
            ⟨d2, ⟨le_rfl, hd2_lt_B.le⟩, hpos_all d2 ⟨le_rfl, hd2_lt_B.le⟩⟩
        have hi1 : IntervalIntegrable (fun s => (effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) volume d2 pB.β :=
          ((((effDist_continuousOn θ₁ 0).pow _).sub continuousOn_const).mono
            (fun _ (hs : _ ∈ Icc d2 pB.β) => hs.2.trans pB.hβ1)).intervalIntegrable_of_Icc hd2_lt_B.le
        have hi2 : IntervalIntegrable (fun s => (effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) volume d2 pB.β :=
          ((((effDist_continuousOn θ₂ 0).pow _).sub continuousOn_const).mono
            (fun _ (hs : _ ∈ Icc d2 pB.β) => hs.2.trans pB.hβ1)).intervalIntegrable_of_Icc hd2_lt_B.le
        rw [intervalIntegral.integral_sub hi1 hi2] at hpos_int
        dsimp [xB1, xB2] at hpos_int; linarith
      have hψ_pos : 0 < aB * (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) :=
        mul_pos_of_neg_of_neg haB_neg (sub_neg.mpr hdσ_B_neg)
      dsimp [aB] at hψ_pos; linarith [hpsi_top.1]
    · have hconv := duopoly_ap_convex_const_on_nonpos M hm pA pB h2 le_rfl hdisj.le hAB.le le_rfl
        hσ2_βA_le hσ2_B_le
      have hFA2_B : effDist M θ₂ 0 pB.β = effDist M θ₂ 0 pA.β := hconv.2
      have hFA2_const_B : ∀ t ∈ Icc pA.β pB.β, effDist M θ₂ 0 t = effDist M θ₂ 0 pA.β := fun t ht => by
        apply le_antisymm
        · rw [← hFA2_B]; exact vs_effDist_monotoneOn θ₂ 0 (ht.2.trans pB.hβ1) pB.hβ1 ht.2
        · exact vs_effDist_monotoneOn θ₂ 0 pA.hβ1 (ht.2.trans pB.hβ1) ht.1
      have haB_neg : aB < 0 := by
        have hFm := vs_effDist_monotoneOn θ₁ 0 pA.hβ1 pB.hβ1 hAB.le
        dsimp [aA, aB] at haA_neg ⊢; linarith
      have hψ_B_lt := hpsi_top.2 ⟨pB.β, ⟨le_rfl, pB.hβ1⟩, by dsimp [aB] at haB_neg; linarith⟩
      have hdσ_B_pos : 0 < apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β := by
        by_contra hle; push Not at hle
        have hnn := mul_nonneg_of_nonpos_of_nonpos (by dsimp [aB] at haB_neg; linarith :
          effDist M θ₂ 0 pB.β - effDist M θ₁ 0 pB.β ≤ 0) hle
        linarith [hψ_B_lt]
      have hσ1_B_lt : apSigma M pA pB θ₁ pB.β < apSigma M pA pB θ₂ pB.β := by linarith
      have hrat_βB : (-apSigma M pA pB θ₁ pB.β) / xA1 < (-apSigma M pA pB θ₂ pB.β) / xA2 := by
        have hsub1 := hσ_poolB_sub (θ := θ₁) le_rfl hAB.le le_rfl
        have hsub2 := hσ_poolB_sub (θ := θ₂) le_rfl hAB.le le_rfl
        have hint2 : ∫ s in pA.β..pB.β, ((effDist M θ₂ 0 s) ^ (M.n - 1) - xB2) =
            (pB.β - pA.β) * ((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) := by
          have hc : ∀ s ∈ uIcc pA.β pB.β,
              (effDist M θ₂ 0 s) ^ (M.n - 1) - xB2 = (effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2 := by
            intro s hs; rw [uIcc_of_le hAB.le] at hs; rw [hFA2_const_B s hs]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
        have hint1 : (pB.β - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) ≤
            ∫ s in pA.β..pB.β, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) := by
          calc (pB.β - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1)
              = ∫ _s in pA.β..pB.β, ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ s in pA.β..pB.β, ((effDist M θ₁ 0 s) ^ (M.n - 1) - xB1) :=
                intervalIntegral.integral_mono_on hAB.le intervalIntegrable_const
                  ((((effDist_continuousOn θ₁ 0).pow _).sub continuousOn_const).mono
                    (fun _ (hs : _ ∈ Icc pA.β pB.β) => hs.2.trans pB.hβ1)
                    |>.intervalIntegrable_of_Icc hAB.le)
                  (fun s hs => by
                    have hFm := vs_effDist_monotoneOn θ₁ 0 pA.hβ1 (hs.2.trans pB.hβ1) hs.1
                    exact sub_le_sub_right (pow_le_pow_left₀ (effDist_nonneg θ₁ 0 pA.hβ1) hFm (M.n - 1)) xB1)
        have h2_eq : apSigma M pA pB θ₂ pB.β / xA2 = apSigma M pA pB θ₂ pA.β / xA2 +
            (pB.β - pA.β) * (((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) / xA2) := by
          have heq : apSigma M pA pB θ₂ pB.β = apSigma M pA pB θ₂ pA.β +
              (pB.β - pA.β) * ((effDist M θ₂ 0 pA.β) ^ (M.n - 1) - xB2) := by
            dsimp [xB2] at hint2; linarith
          rw [heq, add_div, mul_div_assoc]
        have h1_ge : apSigma M pA pB θ₁ pA.β / xA1 +
            (pB.β - pA.β) * (((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) / xA1) ≤
            apSigma M pA pB θ₁ pB.β / xA1 := by
          have hle : apSigma M pA pB θ₁ pA.β +
              (pB.β - pA.β) * ((effDist M θ₁ 0 pA.β) ^ (M.n - 1) - xB1) ≤
              apSigma M pA pB θ₁ pB.β := by dsimp [xB1] at hint1; linarith
          have := div_le_div_of_nonneg_right hle hxA1_pos.le
          simpa [add_div, mul_div_assoc] using this
        have hlt : apSigma M pA pB θ₂ pB.β / xA2 < apSigma M pA pB θ₁ pB.β / xA1 := by
          have hmul_lt := mul_lt_mul_of_pos_left hstagger (sub_pos.mpr hAB)
          linarith
        rw [neg_div, neg_div]; linarith
      have hFA1_B_ge : effDist M θ₁ 0 pA.β ≤ effDist M θ₁ 0 pB.β :=
        vs_effDist_monotoneOn θ₁ 0 pA.hβ1 pB.hβ1 hAB.le
      have hFA1_B_pos : 0 < effDist M θ₁ 0 pB.β := lt_of_lt_of_le hFA1_pos hFA1_B_ge
      have hG1_B : xA1 / (effDist M θ₁ 0 pB.β) ^ (M.n - 1) <
          xA2 / (effDist M θ₂ 0 pB.β) ^ (M.n - 1) := by
        rw [hFA2_B]
        exact lt_of_le_of_lt
          (div_le_div_of_nonneg_left hxA1_pos.le (pow_pos hFA1_pos _)
            (pow_le_pow_left₀ hFA1_pos.le hFA1_B_ge _)) hG1
      have hmul : (-apSigma M pA pB θ₁ pB.β) / (effDist M θ₁ 0 pB.β) ^ (M.n - 1) <
          (-apSigma M pA pB θ₂ pB.β) / (effDist M θ₂ 0 pB.β) ^ (M.n - 1) := by
        have h1' : (-apSigma M pA pB θ₁ pB.β) / (effDist M θ₁ 0 pB.β) ^ (M.n - 1) =
            ((-apSigma M pA pB θ₁ pB.β) / xA1) * (xA1 / (effDist M θ₁ 0 pB.β) ^ (M.n - 1)) := by
          field_simp [hxA1_pos.ne', (pow_pos hFA1_B_pos (M.n - 1)).ne']
        have h2' : (-apSigma M pA pB θ₂ pB.β) / (effDist M θ₂ 0 pB.β) ^ (M.n - 1) =
            ((-apSigma M pA pB θ₂ pB.β) / xA2) * (xA2 / (effDist M θ₂ 0 pB.β) ^ (M.n - 1)) := by
          field_simp [hxA2_pos.ne', (pow_pos (by rwa [hFA2_B] : 0 < effDist M θ₂ 0 pB.β) (M.n - 1)).ne']
        rw [h1', h2']
        exact mul_lt_mul'' hrat_βB hG1_B (div_nonneg (by linarith) hxA1_pos.le)
          (div_nonneg hxA1_pos.le (pow_nonneg hFA1_B_pos.le _))
      have hpB_lt1 : pB.β < 1 := lt_of_le_of_ne pB.hβ1 fun heq => by
        have : aB = 0 := by dsimp [aB]; rw [heq, vs_effDist_one, vs_effDist_one, sub_self]
        linarith
      have htop_rat := duopoly_ap_top_ratio_mono M hm pA pB h1 h2 (by rw [hβmax]; exact hpB_lt1)
        (by rw [hβmax]; exact hσ1_B_lt) (by rw [hβmax]; exact hσ2_B_le)
        (by rw [hβmax]; dsimp [aB] at haB_neg; linarith)
      rw [hβmax] at htop_rat
      linarith

/-- Core uniqueness lemma (Theorem S2.4 with `pA.r ≤ pB.r` and `pA.r < 1`):
every two SR continuations induce identical endpoint values `FA(pA.r), FA(pA.β), FA(pB.r), FA(pB.β)`. -/
lemma duopoly_ap_endpoints_eq_of_le (M : Market) (hm : M.m = 2) (pA pB : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm pA pB) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm pA pB) θ')
    (hrAB : pA.r ≤ pB.r) :
    effDist M θ' 0 pA.r = effDist M θ 0 pA.r ∧
    effDist M θ' 0 pA.β = effDist M θ 0 pA.β ∧
    effDist M θ' 0 pB.r = effDist M θ 0 pB.r ∧
    effDist M θ' 0 pB.β = effDist M θ 0 pB.β := by
  -- Helper: given any `(θ₁, θ₂)` SR, `dF` is constant on `[pA.r, pB.r]`
  have hconst_r : ∀ {θ₁ θ₂ : VisitStrategy M},
      IsSR M (duopolyAPProfile M hm pA pB) θ₁ → IsSR M (duopolyAPProfile M hm pA pB) θ₂ →
      ∀ v ∈ Icc pA.r pB.r,
        effDist M θ₂ 0 v - effDist M θ₁ 0 v = effDist M θ₂ 0 pA.r - effDist M θ₁ 0 pA.r := by
    intro θ₁ θ₂ h1 h2 v hv
    have c1 := duopoly_ap_capture_below_rB M hm pA pB h1 hrAB v hv
    have c2 := duopoly_ap_capture_below_rB M hm pA pB h2 hrAB v hv
    linarith
  -- Main contradiction engine assuming normalized signs on `(θ₁, θ₂)`
  suffices hmain : ∀ {θ₁ θ₂ : VisitStrategy M},
      IsSR M (duopolyAPProfile M hm pA pB) θ₁ → IsSR M (duopolyAPProfile M hm pA pB) θ₂ →
      let a₀ := effDist M θ₂ 0 pA.r - effDist M θ₁ 0 pA.r
      let aA := effDist M θ₂ 0 pA.β - effDist M θ₁ 0 pA.β
      let aB := effDist M θ₂ 0 pB.β - effDist M θ₁ 0 pB.β
      (0 < a₀ ∨
       (a₀ = 0 ∧ pB.β ≤ pA.β ∧ (0 < aB ∨ (aB = 0 ∧ 0 < aA))) ∨
       (a₀ = 0 ∧ pA.β < pB.β ∧ (0 < aA ∨ (aA = 0 ∧ 0 < aB)))) → False by
    have h0 : effDist M θ' 0 pA.r = effDist M θ 0 pA.r := by
      rcases lt_trichotomy (effDist M θ 0 pA.r) (effDist M θ' 0 pA.r) with hlt | heq | hgt
      · exact False.elim (hmain hSR hSR' (Or.inl (sub_pos.mpr hlt)))
      · exact heq.symm
      · exact False.elim (hmain hSR' hSR (Or.inl (sub_pos.mpr hgt)))
    have hrB_eq : effDist M θ' 0 pB.r = effDist M θ 0 pB.r := by
      have hc := hconst_r hSR hSR' pB.r ⟨hrAB, le_rfl⟩; linarith
    rcases le_or_gt pB.β pA.β with hBA | hAB
    · have hB : effDist M θ' 0 pB.β = effDist M θ 0 pB.β := by
        rcases lt_trichotomy (effDist M θ 0 pB.β) (effDist M θ' 0 pB.β) with hlt | heq | hgt
        · exact False.elim (hmain hSR hSR' (Or.inr (Or.inl ⟨sub_eq_zero.mpr h0, hBA, Or.inl (sub_pos.mpr hlt)⟩)))
        · exact heq.symm
        · exact False.elim (hmain hSR' hSR (Or.inr (Or.inl ⟨sub_eq_zero.mpr h0.symm, hBA, Or.inl (sub_pos.mpr hgt)⟩)))
      have hA : effDist M θ' 0 pA.β = effDist M θ 0 pA.β := by
        rcases lt_trichotomy (effDist M θ 0 pA.β) (effDist M θ' 0 pA.β) with hlt | heq | hgt
        · exact False.elim (hmain hSR hSR'
            (Or.inr (Or.inl ⟨sub_eq_zero.mpr h0, hBA, Or.inr ⟨sub_eq_zero.mpr hB, sub_pos.mpr hlt⟩⟩)))
        · exact heq.symm
        · exact False.elim (hmain hSR' hSR
            (Or.inr (Or.inl ⟨sub_eq_zero.mpr h0.symm, hBA, Or.inr ⟨sub_eq_zero.mpr hB.symm, sub_pos.mpr hgt⟩⟩)))
      exact ⟨h0, hA, hrB_eq, hB⟩
    · have hA : effDist M θ' 0 pA.β = effDist M θ 0 pA.β := by
        rcases lt_trichotomy (effDist M θ 0 pA.β) (effDist M θ' 0 pA.β) with hlt | heq | hgt
        · exact False.elim (hmain hSR hSR' (Or.inr (Or.inr ⟨sub_eq_zero.mpr h0, hAB, Or.inl (sub_pos.mpr hlt)⟩)))
        · exact heq.symm
        · exact False.elim (hmain hSR' hSR (Or.inr (Or.inr ⟨sub_eq_zero.mpr h0.symm, hAB, Or.inl (sub_pos.mpr hgt)⟩)))
      have hB : effDist M θ' 0 pB.β = effDist M θ 0 pB.β := by
        rcases lt_trichotomy (effDist M θ 0 pB.β) (effDist M θ' 0 pB.β) with hlt | heq | hgt
        · exact False.elim (hmain hSR hSR'
            (Or.inr (Or.inr ⟨sub_eq_zero.mpr h0, hAB, Or.inr ⟨sub_eq_zero.mpr hA, sub_pos.mpr hlt⟩⟩)))
        · exact heq.symm
        · exact False.elim (hmain hSR' hSR
            (Or.inr (Or.inr ⟨sub_eq_zero.mpr h0.symm, hAB, Or.inr ⟨sub_eq_zero.mpr hA.symm, sub_pos.mpr hgt⟩⟩)))
      exact ⟨h0, hA, hrB_eq, hB⟩
  -- Prove `hmain`!
  intro θ₁ θ₂ h1 h2 a₀ aA aB hnorm
  have ha0_nn : 0 ≤ a₀ := by
    rcases hnorm with h | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hdF_rB : effDist M θ₂ 0 pB.r - effDist M θ₁ 0 pB.r = a₀ := hconst_r h1 h2 pB.r ⟨hrAB, le_rfl⟩
  set xA1 := poolAvg M.n (effDist M θ₁ 0 pA.r) (effDist M θ₁ 0 pA.β)
  set xA2 := poolAvg M.n (effDist M θ₂ 0 pA.r) (effDist M θ₂ 0 pA.β)
  set xB1 := poolAvg M.n (effDist M θ₁ (rivalIdx M) pB.r) (effDist M θ₁ (rivalIdx M) pB.β)
  set xB2 := poolAvg M.n (effDist M θ₂ (rivalIdx M) pB.r) (effDist M θ₂ (rivalIdx M) pB.β)
  set dxA := xA2 - xA1
  set dxB := xB2 - xB1
  have hFB_diff : ∀ v ≤ 1, effDist M θ₂ (rivalIdx M) v - effDist M θ₁ (rivalIdx M) v =
      -(effDist M θ₂ 0 v - effDist M θ₁ 0 v) := fun v hv => by
    have s1 := duopoly_effDist_sum M hm θ₁ hv
    have s2 := duopoly_effDist_sum M hm θ₂ hv
    linarith
  -- Helper: sign of `dxA` from `(a₀, aA)` and `dxB` from `(a₀, aB)`
  have hdxA_nn : 0 ≤ aA → 0 ≤ dxA := fun haA => by
    rcases eq_or_lt_of_le ha0_nn with h0eq | h0lt
    · rcases eq_or_lt_of_le haA with hAeq | hAlt
      · have e1 : effDist M θ₂ 0 pA.r = effDist M θ₁ 0 pA.r := by dsimp [a₀] at h0eq; linarith
        have e2 : effDist M θ₂ 0 pA.β = effDist M θ₁ 0 pA.β := by dsimp [aA] at hAeq; linarith
        dsimp [dxA, xA2, xA1]; rw [e1, e2, sub_self]
      · exact (sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1)
          (effDist_nonneg θ₁ 0 pA.hβ1) (by dsimp [a₀] at h0eq; linarith) (by linarith) (Or.inr (by linarith)))).le
    · exact (sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1)
        (effDist_nonneg θ₁ 0 pA.hβ1) (by linarith) (by linarith) (Or.inl (by linarith)))).le
  have hdxA_pos : 0 ≤ aA → (0 < a₀ ∨ 0 < aA) → 0 < dxA := fun haA hst =>
    sub_pos.mpr (poolAvg_diff_pos M.hn (effDist_nonneg θ₁ 0 pA.hr1) (effDist_nonneg θ₁ 0 pA.hβ1)
      (by linarith) (by linarith) (hst.imp (fun h => by linarith) (fun h => by linarith)))
  have hdxB_np : 0 ≤ aB → dxB ≤ 0 := fun haB => by
    have hrB := hFB_diff pB.r pB.hr1; rw [hdF_rB] at hrB
    have hβB := hFB_diff pB.β pB.hβ1
    have hle_r : effDist M θ₂ (rivalIdx M) pB.r ≤ effDist M θ₁ (rivalIdx M) pB.r := by linarith
    have hle_β : effDist M θ₂ (rivalIdx M) pB.β ≤ effDist M θ₁ (rivalIdx M) pB.β := by
      dsimp [aB] at haB; linarith
    rcases eq_or_lt_of_le ha0_nn with h0eq | h0lt
    · rcases eq_or_lt_of_le haB with hBeq | hBlt
      · have e1 : effDist M θ₂ (rivalIdx M) pB.r = effDist M θ₁ (rivalIdx M) pB.r := by linarith
        have e2 : effDist M θ₂ (rivalIdx M) pB.β = effDist M θ₁ (rivalIdx M) pB.β := by dsimp [aB] at hBeq; linarith
        dsimp [dxB, xB2, xB1]; rw [e1, e2, sub_self]
      · have hlt_β : effDist M θ₂ (rivalIdx M) pB.β < effDist M θ₁ (rivalIdx M) pB.β := by
          dsimp [aB] at hBlt; linarith
        have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
          (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β (Or.inr hlt_β)
        dsimp [dxB, xB2, xB1]; linarith
    · have hlt_r : effDist M θ₂ (rivalIdx M) pB.r < effDist M θ₁ (rivalIdx M) pB.r := by linarith
      have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
        (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β (Or.inl hlt_r)
      dsimp [dxB, xB2, xB1]; linarith
  have hdxB_neg : 0 ≤ aB → (0 < a₀ ∨ 0 < aB) → dxB < 0 := fun haB hst => by
    have hrB := hFB_diff pB.r pB.hr1; rw [hdF_rB] at hrB
    have hβB := hFB_diff pB.β pB.hβ1
    have hle_r : effDist M θ₂ (rivalIdx M) pB.r ≤ effDist M θ₁ (rivalIdx M) pB.r := by linarith
    have hle_β : effDist M θ₂ (rivalIdx M) pB.β ≤ effDist M θ₁ (rivalIdx M) pB.β := by
      dsimp [aB] at haB; linarith
    have hst' : effDist M θ₂ (rivalIdx M) pB.r < effDist M θ₁ (rivalIdx M) pB.r ∨
        effDist M θ₂ (rivalIdx M) pB.β < effDist M θ₁ (rivalIdx M) pB.β :=
      hst.imp (fun h => by linarith) (fun h => by dsimp [aB] at h; linarith)
    have hlt := poolAvg_diff_pos M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1)
      (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hle_r hle_β hst'
    dsimp [dxB, xB2, xB1]; linarith
  -- Branch 0: Disjoint pools `pA.β ≤ pB.r`
  by_cases hdisj : pA.β ≤ pB.r
  · have haA_eq : aA = a₀ := hconst_r h1 h2 pA.β ⟨pA.hrβ, hdisj⟩
    have hβmax : max pA.β pB.β = pB.β := max_eq_right (hdisj.trans pB.hrβ)
    have hpsi_top := duopoly_ap_psi_top_le_zero M hm pA pB h1 h2
    rw [hβmax] at hpsi_top
    have hdσ_rB_nn : 0 ≤ apSigma M pA pB θ₂ pB.r - apSigma M pA pB θ₁ pB.r := by
      have hsB1 := surplus_zero_of_le_r M (apMech pB) (effDist M θ₁ (rivalIdx M)) pB.hr0 (by rw [apMech_r])
      have hsB2 := surplus_zero_of_le_r M (apMech pB) (effDist M θ₂ (rivalIdx M)) pB.hr0 (by rw [apMech_r])
      unfold apSigma; rw [hsB1, hsB2, sub_zero, sub_zero]
      rw [surplus_apMech_ge_β M pA _ (vs_effDist_monotoneOn θ₂ 0) (fun _ h => effDist_nonneg θ₂ 0 h) hdisj pB.hr1,
          surplus_apMech_ge_β M pA _ (vs_effDist_monotoneOn θ₁ 0) (fun _ h => effDist_nonneg θ₁ 0 h) hdisj pB.hr1]
      have h1_ge : (pA.β - pA.r) * xA1 ≤ (pA.β - pA.r) * xA2 :=
        mul_le_mul_of_nonneg_left (by have := hdxA_nn (by linarith); dsimp [dxA] at this; linarith)
          (sub_nonneg.mpr pA.hrβ)
      have h2_ge : ∫ t in pA.β..pB.r, (effDist M θ₁ 0 t) ^ (M.n - 1) ≤
          ∫ t in pA.β..pB.r, (effDist M θ₂ 0 t) ^ (M.n - 1) := by
        apply intervalIntegral.integral_mono_on hdisj
          ((((effDist_continuousOn θ₁ 0).pow _).mono (fun _ (ht : _ ∈ Icc pA.β pB.r) => ht.2.trans pB.hr1)).intervalIntegrable_of_Icc hdisj)
          ((((effDist_continuousOn θ₂ 0).pow _).mono (fun _ (ht : _ ∈ Icc pA.β pB.r) => ht.2.trans pB.hr1)).intervalIntegrable_of_Icc hdisj)
        intro t ht
        have hc := hconst_r h1 h2 t ⟨pA.hrβ.trans ht.1, ht.2⟩
        exact pow_le_pow_left₀ (effDist_nonneg θ₁ 0 (ht.2.trans pB.hr1)) (by linarith) _
      linarith
    have hdσ_onePool : ∀ t ∈ Icc pB.r pB.β,
        (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
        (apSigma M pA pB θ₂ pB.r - apSigma M pA pB θ₁ pB.r) =
          ∫ s in pB.r..t, (((effDist M θ₂ 0 s) ^ (M.n - 1) - (effDist M θ₁ 0 s) ^ (M.n - 1)) - dxB) := by
      intro t ht
      have hs1 := apSigma_sub M pA pB θ₁ pB.hr1 (ht.2.trans pB.hβ1)
      have hs2 := apSigma_sub M pA pB θ₂ pB.hr1 (ht.2.trans pB.hβ1)
      have hi1 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₁ 0) (vs_effDist_monotoneOn θ₁ 0)
        (fun _ h => effDist_nonneg θ₁ 0 h) pB.hr1 (ht.2.trans pB.hβ1)).sub
        (alloc_intervalIntegrable M (apMech pB) (effDist M θ₁ (rivalIdx M))
          (vs_effDist_monotoneOn θ₁ (rivalIdx M)) (fun _ h => effDist_nonneg θ₁ (rivalIdx M) h)
          pB.hr1 (ht.2.trans pB.hβ1))
      have hi2 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₂ 0) (vs_effDist_monotoneOn θ₂ 0)
        (fun _ h => effDist_nonneg θ₂ 0 h) pB.hr1 (ht.2.trans pB.hβ1)).sub
        (alloc_intervalIntegrable M (apMech pB) (effDist M θ₂ (rivalIdx M))
          (vs_effDist_monotoneOn θ₂ (rivalIdx M)) (fun _ h => effDist_nonneg θ₂ (rivalIdx M) h)
          pB.hr1 (ht.2.trans pB.hβ1))
      have hsub : (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
          (apSigma M pA pB θ₂ pB.r - apSigma M pA pB θ₁ pB.r) =
          ∫ s in pB.r..t,
            ((alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
             (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s)) := by
        rw [intervalIntegral.integral_sub hi2 hi1]; linarith
      rw [hsub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      apply MeasureTheory.integral_congr_ae
      have hne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
      change ∀ᵐ s ∂(volume.restrict (Ioc pB.r t)),
        (alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
        (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s) =
          ((effDist M θ₂ 0 s) ^ (M.n - 1) - (effDist M θ₁ 0 s) ^ (M.n - 1)) - dxB
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with s hst hmem
      have hsA : pA.β ≤ s := hdisj.trans hmem.1.le
      have hsBβ : s < pB.β := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hst) ht.2
      rw [alloc_apMech_ge_β M pA _ hsA, alloc_apMech_ge_β M pA _ hsA,
          alloc_apMech_in_pool M pB _ hmem.1 hsBβ, alloc_apMech_in_pool M pB _ hmem.1 hsBβ]
      dsimp [dxB, xB2, xB1]; ring
    rcases le_or_gt 0 aB with haB_nn | haB_neg
    · have hst0B : 0 < a₀ ∨ 0 < aB := by
        rcases hnorm with h | ⟨h0, _, hB | ⟨_, hA⟩⟩ | ⟨h0, _, hA | ⟨_, hB⟩⟩
        · exact Or.inl h
        · exact Or.inr hB
        · exfalso; linarith
        · exfalso; linarith
        · exact Or.inr hB
      have hdxB_lt : dxB < 0 := hdxB_neg haB_nn hst0B
      have hkeep := duopoly_ap_onePoolA_keep_nonneg M hm pA pB h1 h2 pB.hrβ pB.hβ1 hdσ_onePool
        (by rw [hdF_rB]; exact ha0_nn) hdσ_rB_nn hdxB_lt.le (Or.inr (Or.inr hdxB_lt))
      rcases eq_or_lt_of_le pB.hrβ with hrβ_eq | hrβ_lt
      · have haB_pos : 0 < aB := by
          have : aB = a₀ := by dsimp [aB]; rw [← hrβ_eq, hdF_rB]
          rcases hst0B with h | h <;> linarith
        have hψ_lt := hpsi_top.2 ⟨pB.β, ⟨le_rfl, pB.hβ1⟩, by dsimp [aB] at haB_pos; linarith⟩
        have hdσ_nn : 0 ≤ apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β := by
          rw [← hrβ_eq]; exact hdσ_rB_nn
        have hψ_nn : 0 ≤ aB * (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) :=
          mul_nonneg haB_pos.le hdσ_nn
        dsimp [aB] at hψ_nn; linarith
      · have hdσ_pos : 0 < apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β :=
          hkeep.2.1 pB.β ⟨hrβ_lt, le_rfl⟩
        have haB_pos : 0 < aB := by
          rcases hst0B with h0pos | hBpos
          · have := hkeep.2.2; rw [hdF_rB] at this; dsimp [aB]; linarith
          · exact hBpos
        have hψ_pos : 0 < aB * (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) :=
          mul_pos haB_pos hdσ_pos
        dsimp [aB] at hψ_pos; linarith [hpsi_top.1]
    · -- `aB < 0`, so `a₀ > 0`
      have ha0_pos : 0 < a₀ := by
        rcases hnorm with h | ⟨_, _, hB | ⟨hB, _⟩⟩ | ⟨h0, _, hA | ⟨_, hB⟩⟩
        · exact h
        · linarith
        · linarith
        · linarith
        · linarith
      rcases le_or_gt 0 dxB with hdxB_nn | hdxB_neg'
      · have hψ_pos := duopoly_ap_onePoolA_neg_after_zero M hm pA pB h1 h2 pB.hrβ pB.hβ1
          (fun t ht => by
            rw [alloc_apMech_ge_β M pA _ (hdisj.trans ht.1.le),
                alloc_apMech_ge_β M pA _ (hdisj.trans ht.1.le),
                alloc_apMech_in_pool M pB _ ht.1 ht.2,
                alloc_apMech_in_pool M pB _ ht.1 ht.2]
            dsimp [dxB, xB2, xB1]; ring)
          (by rw [hdF_rB]; exact ha0_pos.le) haB_neg hdxB_nn
        linarith [hpsi_top.1]
      · have hkeep := duopoly_ap_onePoolA_keep_nonneg M hm pA pB h1 h2 pB.hrβ pB.hβ1 hdσ_onePool
          (by rw [hdF_rB]; exact ha0_pos.le) hdσ_rB_nn hdxB_neg'.le (Or.inr (Or.inr hdxB_neg'))
        have := hkeep.2.2; rw [hdF_rB] at this; dsimp [aB] at haB_neg; linarith
  -- Overlapping pools: `pB.r < pA.β`!
  push Not at hdisj
  -- Exact formulas for `σ` on `[pB.r, min pA.β pB.β]`
  have hσ_in_ov : ∀ {θ : VisitStrategy M} (t : ℝ), pB.r ≤ t → t ≤ min pA.β pB.β →
      apSigma M pA pB θ t =
        (t - pA.r) * poolAvg M.n (effDist M θ 0 pA.r) (effDist M θ 0 pA.β) -
        (t - pB.r) * poolAvg M.n (effDist M θ (rivalIdx M) pB.r) (effDist M θ (rivalIdx M) pB.β) := by
    intro θ t ht1 ht2
    unfold apSigma
    rw [surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h)
          (hrAB.trans ht1) (ht2.trans (min_le_left _ _)),
        surplus_apMech_in_pool M pB _ (vs_effDist_monotoneOn θ (rivalIdx M))
          (fun _ h => effDist_nonneg θ (rivalIdx M) h) ht1 (ht2.trans (min_le_right _ _))]
  have hdσ_in_ov : ∀ t, pB.r ≤ t → t ≤ min pA.β pB.β →
      apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t =
        (pB.r - pA.r) * dxA + (t - pB.r) * (dxA - dxB) := fun t ht1 ht2 => by
    rw [hσ_in_ov t ht1 ht2, hσ_in_ov t ht1 ht2]; dsimp [dxA, dxB, xA1, xA2, xB1, xB2]; ring
  -- Also if `pB.r = pB.β`, then `aB = a₀` and we're in Case 1 with `pB.r = pB.β < pA.β`!
  -- Wait: let's split Case 1 (`pB.β ≤ pA.β`) vs Case 2 (`pA.β < pB.β`)!
  rcases le_or_gt pB.β pA.β with hBA | hAB
  · -- ========== CASE 1: `pB.β ≤ pA.β` ==========
    have hβmin : min pA.β pB.β = pB.β := min_eq_right hBA
    have hβmax : max pA.β pB.β = pA.β := max_eq_left hBA
    have hpsi_top := duopoly_ap_psi_top_le_zero M hm pA pB h1 h2
    rw [hβmax] at hpsi_top
    have hdσ_onePoolB : ∀ t ∈ Icc pB.β pA.β,
        (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
        (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) =
          ∫ s in pB.β..t, (dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) -
            (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))) := by
      intro t ht
      have hs1 := apSigma_sub M pA pB θ₁ pB.hβ1 (ht.2.trans pA.hβ1)
      have hs2 := apSigma_sub M pA pB θ₂ pB.hβ1 (ht.2.trans pA.hβ1)
      have hi1 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₁ 0) (vs_effDist_monotoneOn θ₁ 0)
        (fun _ h => effDist_nonneg θ₁ 0 h) pB.hβ1 (ht.2.trans pA.hβ1)).sub
        (alloc_intervalIntegrable M (apMech pB) (effDist M θ₁ (rivalIdx M))
          (vs_effDist_monotoneOn θ₁ (rivalIdx M)) (fun _ h => effDist_nonneg θ₁ (rivalIdx M) h)
          pB.hβ1 (ht.2.trans pA.hβ1))
      have hi2 := (alloc_intervalIntegrable M (apMech pA) (effDist M θ₂ 0) (vs_effDist_monotoneOn θ₂ 0)
        (fun _ h => effDist_nonneg θ₂ 0 h) pB.hβ1 (ht.2.trans pA.hβ1)).sub
        (alloc_intervalIntegrable M (apMech pB) (effDist M θ₂ (rivalIdx M))
          (vs_effDist_monotoneOn θ₂ (rivalIdx M)) (fun _ h => effDist_nonneg θ₂ (rivalIdx M) h)
          pB.hβ1 (ht.2.trans pA.hβ1))
      have hsub : (apSigma M pA pB θ₂ t - apSigma M pA pB θ₁ t) -
          (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) =
          ∫ s in pB.β..t,
            ((alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
             (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s)) := by
        rw [intervalIntegral.integral_sub hi2 hi1]; linarith
      rw [hsub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      apply MeasureTheory.integral_congr_ae
      have hne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
      change ∀ᵐ s ∂(volume.restrict (Ioc pB.β t)),
        (alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s) -
        (alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s) =
          dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) - (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with s hst hmem
      have hsAr : pA.r < s := lt_of_le_of_lt (hrAB.trans pB.hrβ) hmem.1
      have hsAβ : s < pA.β := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hst) ht.2
      rw [alloc_apMech_in_pool M pA _ hsAr hsAβ, alloc_apMech_in_pool M pA _ hsAr hsAβ,
          alloc_apMech_ge_β M pB _ hmem.1.le, alloc_apMech_ge_β M pB _ hmem.1.le]
      dsimp [dxA, xA2, xA1]; ring
    rcases le_or_gt 0 aB with haB_nn | haB_neg
    · -- Subcase 1a (`aB ≥ 0, aA ≥ 0`) & 1b (`aB ≥ 0, aA < 0`)
      have hdσ_βB := hdσ_in_ov pB.β pB.hrβ (by rw [hβmin])
      rcases le_or_gt 0 aA with haA_nn | haA_neg
      · -- Subcase 1a: `aB ≥ 0, aA ≥ 0`
        have hdxA0 : 0 ≤ dxA := hdxA_nn haA_nn
        have hdxB0 : dxB ≤ 0 := hdxB_np haB_nn
        have hst : 0 < a₀ ∨ 0 < aB ∨ 0 < aA := by
          rcases hnorm with h | ⟨_, _, hB | ⟨_, hA⟩⟩ | ⟨_, hAB', _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr hA)
          · linarith
        have hdiff_pos : 0 < dxA - dxB := by
          rcases hst with h0 | hB | hA
          · linarith [hdxA_pos haA_nn (Or.inl h0), hdxB_neg haB_nn (Or.inl h0)]
          · linarith [hdxB_neg haB_nn (Or.inr hB)]
          · linarith [hdxA_pos haA_nn (Or.inr hA)]
        have hdσ_βB_nn : 0 ≤ apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β := by
          rw [hdσ_βB]; nlinarith [sub_nonneg.mpr hrAB, sub_nonneg.mpr pB.hrβ]
        -- Also if `a₀ > 0`, `aB ≥ a₀ > 0` (either `pB.r = pB.β` or `dσ > 0` on `(pB.r, pB.β]`)!
        have haB_ge_a0 : a₀ ≤ aB := by
          rcases eq_or_lt_of_le pB.hrβ with hrβ_eq | hrβ_lt
          · dsimp [aB]; rw [← hrβ_eq, hdF_rB]
          · have hmono := duopoly_ap_dF_mono_of_dsigma_pos M hm pA pB h1 h2 pB.hrβ pB.hβ1
              (fun t ht => by
                rw [hdσ_in_ov t ht.1.le (by rw [hβmin]; exact ht.2.le)]
                nlinarith [sub_nonneg.mpr hrAB, sub_pos.mpr ht.1])
            rw [hdF_rB] at hmono; exact hmono
        have hstrictB : 0 < aB ∨ 0 < apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β ∨ 0 < dxA := by
          rcases hst with h0 | hB | hA
          · exact Or.inl (lt_of_lt_of_le h0 haB_ge_a0)
          · exact Or.inl hB
          · exact Or.inr (Or.inr (hdxA_pos haA_nn (Or.inr hA)))
        have hkeep := duopoly_ap_onePoolB_keep_nonneg M hm pA pB h1 h2 hBA pA.hβ1 hdσ_onePoolB
          haB_nn hdσ_βB_nn hdxA0 hstrictB
        have haA_pos : 0 < aA := by
          rcases hst with h0 | hB | hA
          · exact lt_of_lt_of_le (lt_of_lt_of_le h0 haB_ge_a0) hkeep.2.2
          · exact lt_of_lt_of_le hB hkeep.2.2
          · exact hA
        have hψ_lt := hpsi_top.2 ⟨pA.β, ⟨le_rfl, pA.hβ1⟩, by dsimp [aA] at haA_pos; linarith⟩
        have hdσ_A_nn : 0 ≤ apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β := by
          rcases eq_or_lt_of_le hBA with hBAeq | hBAlt
          · rw [← hBAeq]; exact hdσ_βB_nn
          · exact (hkeep.2.1 pA.β ⟨hBAlt, le_rfl⟩).le
        have hψ_nn : 0 ≤ aA * (apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β) :=
          mul_nonneg haA_pos.le hdσ_A_nn
        dsimp [aA] at hψ_nn; linarith
      · -- Subcase 1b: `aB ≥ 0, aA < 0`
        have h0B_pos : 0 < a₀ ∨ 0 < aB := by
          rcases hnorm with h | ⟨_, _, hB | ⟨_, hA⟩⟩ | ⟨_, hAB', _⟩
          · exact Or.inl h
          · exact Or.inr hB
          · linarith
          · linarith
        have hdxB_lt : dxB < 0 := hdxB_neg haB_nn h0B_pos
        rcases le_or_gt 0 dxA with hdxA_nn' | hdxA_neg
        · have hdσ_βB_nn : 0 ≤ apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β := by
            rw [hdσ_βB]; nlinarith [sub_nonneg.mpr hrAB, sub_nonneg.mpr pB.hrβ]
          have hstrictB : 0 < aB ∨ 0 < apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β ∨ 0 < dxA := by
            rcases eq_or_lt_of_le pB.hrβ with hrβ_eq | hrβ_lt
            · left; have : aB = a₀ := by dsimp [aB]; rw [← hrβ_eq, hdF_rB]
              rcases h0B_pos with h | h <;> linarith
            · right; left; rw [hdσ_βB]; nlinarith [sub_nonneg.mpr hrAB, sub_pos.mpr hrβ_lt]
          have hkeep := duopoly_ap_onePoolB_keep_nonneg M hm pA pB h1 h2 hBA pA.hβ1 hdσ_onePoolB
            haB_nn hdσ_βB_nn hdxA_nn' hstrictB
          have := hkeep.2.2; dsimp [aA, aB] at haA_neg haB_nn; linarith
        · have hψ_pos := duopoly_ap_onePoolB_neg_after_zero M hm pA pB h1 h2 hBA pA.hβ1
            (fun t ht => by
              rw [alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans pB.hrβ) ht.1) ht.2,
                  alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans pB.hrβ) ht.1) ht.2,
                  alloc_apMech_ge_β M pB _ ht.1.le, alloc_apMech_ge_β M pB _ ht.1.le]
              dsimp [dxA, xA2, xA1]; ring)
            haB_nn haA_neg hdxA_neg.le
          linarith [hpsi_top.1]
    · -- Subcase 1c: `a₀ > 0` and `aB < 0`
      have ha0_pos : 0 < a₀ := by
        rcases hnorm with h | ⟨_, _, hB | ⟨hB, _⟩⟩ | ⟨_, hAB', _⟩
        · exact h
        · linarith
        · linarith
        · linarith
      have hrB_lt_βB : pB.r < pB.β := lt_of_le_of_ne pB.hrβ fun heq => by
        have : aB = a₀ := by dsimp [aB]; rw [← heq, hdF_rB]
        linarith
      obtain ⟨hFB2_inc, t₁, ht₁, t₂, ht₂, ht₁₂, hσ2_t₁, hσ1_t₁, hσ2_t₂, hσ1_t₂⟩ :=
        duopoly_ap_drop_witness M hm pA pB h1 h2 hrB_lt_βB pB.hβ1 (by rw [hdF_rB]; linarith)
      have hxB2_lt : xB2 < (effDist M θ₂ (rivalIdx M) pB.β) ^ (M.n - 1) :=
        (vs_poolAvg_strict_bounds M.hn (effDist_nonneg θ₂ (rivalIdx M) pB.hr1) hFB2_inc).2
      have hxA2_pos : 0 < xA2 := by
        have hF2r_pos : 0 < effDist M θ₂ 0 pA.r :=
          lt_of_le_of_lt (effDist_nonneg θ₁ 0 pA.hr1) (by dsimp [a₀] at ha0_pos; linarith)
        have hge := (vs_poolAvg_bounds M.hn hF2r_pos.le
          (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ)).1
        exact lt_of_lt_of_le (pow_pos hF2r_pos _) hge
      have hσ2_rB_nn : 0 ≤ (pB.r - pA.r) * xA2 := mul_nonneg (sub_nonneg.mpr hrAB) hxA2_pos.le
      have hσ2_t₁_eq := hσ_in_ov (θ := θ₂) t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)
      have hσ2_βB_eq := hσ_in_ov (θ := θ₂) pB.β pB.hrβ (by rw [hβmin])
      have hxA2_le_xB2 : xA2 ≤ xB2 := by
        have : (pB.r - pA.r) * xA2 + (t₁ - pB.r) * (xA2 - xB2) ≤ 0 := by
          dsimp [xA2, xB2]; linarith
        nlinarith [sub_pos.mpr ht₁.1]
      have hσ2_βB_le : apSigma M pA pB θ₂ pB.β ≤ 0 := by
        have : apSigma M pA pB θ₂ pB.β = apSigma M pA pB θ₂ t₁ + (pB.β - t₁) * (xA2 - xB2) := by
          rw [hσ2_βB_eq, hσ2_t₁_eq]; dsimp [xA2, xB2]; ring
        nlinarith [sub_pos.mpr ht₁.2]
      -- On `(pB.β, pA.β]`, `σ₂' = xA2 - FB2^(n-1) ≤ xB2 - FB2(pB.β)^(n-1) < 0`, so `σ₂ < 0` and `FA2` constant!
      have hσ2_top_sub : ∀ {a b : ℝ}, pB.β ≤ a → a ≤ b → b ≤ pA.β →
          apSigma M pA pB θ₂ b - apSigma M pA pB θ₂ a =
            ∫ s in a..b, (xA2 - (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1)) := by
        intro a b hBa hab hbA
        rw [apSigma_sub M pA pB θ₂ ((hab.trans hbA).trans pA.hβ1) (hbA.trans pA.hβ1)]
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        apply MeasureTheory.integral_congr_ae
        have hne : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
        change ∀ᵐ s ∂(volume.restrict (Ioc a b)),
          alloc M (apMech pA) (effDist M θ₂ 0) s - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) s =
            xA2 - (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1)
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with s hsb hmem
        rw [alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans (pB.hrβ.trans hBa)) hmem.1)
              (lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hsb) hbA),
            alloc_apMech_ge_β M pB _ (hBa.trans hmem.1.le)]
      have hσ2_neg_on : ∀ t ∈ Ioc pB.β pA.β, apSigma M pA pB θ₂ t < 0 := by
        intro t ht
        have hsub := hσ2_top_sub le_rfl ht.1.le ht.2
        have hle_int : ∫ s in pB.β..t, (xA2 - (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1)) ≤
            ∫ _s in pB.β..t, (xA2 - (effDist M θ₂ (rivalIdx M) pB.β) ^ (M.n - 1)) := by
          apply intervalIntegral.integral_mono_on ht.1.le
            (((continuousOn_const.sub ((effDist_continuousOn θ₂ (rivalIdx M)).pow _)).mono
              (fun _ (hs : _ ∈ Icc pB.β t) => hs.2.trans (ht.2.trans pA.hβ1))).intervalIntegrable_of_Icc ht.1.le)
            intervalIntegrable_const
          intro s hs
          have hFm := vs_effDist_monotoneOn θ₂ (rivalIdx M) pB.hβ1 (hs.2.trans (ht.2.trans pA.hβ1)) hs.1
          exact sub_le_sub_left (pow_le_pow_left₀ (effDist_nonneg θ₂ (rivalIdx M) pB.hβ1) hFm (M.n - 1)) xA2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        have hneg_sl : xA2 - (effDist M θ₂ (rivalIdx M) pB.β) ^ (M.n - 1) < 0 := by linarith
        have hprod_neg : (t - pB.β) * (xA2 - (effDist M θ₂ (rivalIdx M) pB.β) ^ (M.n - 1)) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) hneg_sl
        linarith
      have hFA2_const : ∀ t ∈ Icc pB.β pA.β, effDist M θ₂ 0 t = effDist M θ₂ 0 pB.β := fun t ht =>
        duopoly_ap_effDist_const_of_sigma_neg M hm pA pB h2 ht.1 (ht.2.trans pA.hβ1)
          (fun s hs => hσ2_neg_on s ⟨hs.1, hs.2.le.trans ht.2⟩)
      have hdF_neg_on : ∀ t ∈ Icc pB.β pA.β, effDist M θ₂ 0 t - effDist M θ₁ 0 t ≤ aB := fun t ht => by
        rw [hFA2_const t ht]
        have hFm := vs_effDist_monotoneOn θ₁ 0 pB.hβ1 (ht.2.trans pA.hβ1) ht.1
        dsimp [aB]; linarith
      have haA_neg : aA < 0 := lt_of_le_of_lt (hdF_neg_on pA.β ⟨hBA, le_rfl⟩) haB_neg
      have hψ_A_lt := hpsi_top.2 ⟨pA.β, ⟨le_rfl, pA.hβ1⟩, by dsimp [aA] at haA_neg; linarith⟩
      have hdσ_A_pos : 0 < apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β := by
        by_contra hle; push Not at hle
        have hnn : 0 ≤ (effDist M θ₂ 0 pA.β - effDist M θ₁ 0 pA.β) *
            (apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₁ pA.β) :=
          mul_nonneg_of_nonpos_of_nonpos (by dsimp [aA] at haA_neg; linarith) hle
        linarith [hψ_A_lt]
      -- Split on `dσ(pB.β) ≤ 0` vs `dσ(pB.β) > 0`
      rcases le_or_gt (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) 0 with hdσB_le | hdσB_pos
      · rcases eq_or_lt_of_le hBA with hBAeq | hBAlt
        · rw [hBAeq] at hdσB_le; linarith
        · rcases le_or_gt dxA 0 with hdxA_le | hdxA_pos'
          · have hsub := hdσ_onePoolB pA.β ⟨hBA, le_rfl⟩
            have hle_int : ∫ s in pB.β..pA.β, (dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) -
                (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))) ≤ 0 := by
              have hnn : 0 ≤ ∫ s in pB.β..pA.β, -(dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) -
                  (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))) := by
                apply intervalIntegral.integral_nonneg hBA
                intro s hs
                have hd := hdF_neg_on s hs
                have hFB_lt : effDist M θ₁ (rivalIdx M) s < effDist M θ₂ (rivalIdx M) s := by
                  have h := hFB_diff s (hs.2.trans pA.hβ1); linarith
                have hpow := pow_le_pow_left₀ (effDist_nonneg θ₁ (rivalIdx M) (hs.2.trans pA.hβ1)) hFB_lt.le (M.n - 1)
                linarith
              rw [intervalIntegral.integral_neg] at hnn; linarith
            linarith
          · -- `dxA > 0` ⇒ `dxB ≥ dxA`, and (G2) on side B gives `dσ(pA.β) ≤ dσ(pB.β) ≤ 0`!
            have hdσ_t₁ : apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁ ≤ 0 := by linarith
            rw [hdσ_in_ov t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)] at hdσ_t₁
            have hdxA_le_dxB : dxA ≤ dxB := by
              by_contra hlt; push Not at hlt
              have h1 := mul_nonneg (sub_nonneg.mpr hrAB) hdxA_pos'.le
              have h2 := mul_pos (sub_pos.mpr ht₁.1) (sub_pos.mpr hlt)
              linarith
            have hFB2_r_lt : effDist M θ₂ (rivalIdx M) pB.r < effDist M θ₁ (rivalIdx M) pB.r := by
              have h := hFB_diff pB.r pB.hr1; rw [hdF_rB] at h; linarith
            have hFB1_β_lt : effDist M θ₁ (rivalIdx M) pB.β < effDist M θ₂ (rivalIdx M) pB.β := by
              have h := hFB_diff pB.β pB.hβ1; dsimp [aB] at haB_neg; linarith
            have hG2 := duopoly_poolAvg_sub_lt_pow_sub M.hn
              (effDist_nonneg θ₂ (rivalIdx M) pB.hr1) hFB2_r_lt
              (vs_effDist_monotoneOn θ₁ (rivalIdx M) pB.hr1 pB.hβ1 pB.hrβ) hFB1_β_lt
            have hsub := hdσ_onePoolB pA.β ⟨hBA, le_rfl⟩
            have hle_int : ∫ s in pB.β..pA.β, (dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) -
                (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))) ≤ 0 := by
              have hnn : 0 ≤ ∫ s in pB.β..pA.β, -(dxA + ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) -
                  (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1))) := by
                apply intervalIntegral.integral_nonneg hBA
                intro s hs
                have hFB2_s : effDist M θ₂ (rivalIdx M) s = effDist M θ₂ (rivalIdx M) pB.β + (M.F s - M.F pB.β) := by
                  have s1 := duopoly_effDist_sum M hm θ₂ (hs.2.trans pA.hβ1)
                  have s2 := duopoly_effDist_sum M hm θ₂ pB.hβ1
                  have hc := hFA2_const s hs
                  linarith
                have hFB1_inc := effDist_le_F_diff θ₁ (rivalIdx M) hs.1 (hs.2.trans pA.hβ1)
                have hshift := pow_diff_mono_shift M.hn (effDist_nonneg θ₁ (rivalIdx M) pB.hβ1)
                  hFB1_β_lt.le hFB1_inc.1 hFB1_inc.2
                have hFB1_s : effDist M θ₁ (rivalIdx M) pB.β + (effDist M θ₁ (rivalIdx M) s - effDist M θ₁ (rivalIdx M) pB.β) =
                    effDist M θ₁ (rivalIdx M) s := by ring
                rw [hFB1_s, ← hFB2_s] at hshift
                dsimp [dxB, xB2, xB1] at hdxA_le_dxB; linarith
              rw [intervalIntegral.integral_neg] at hnn; linarith
            linarith
      · -- Sub-subcase `dσ(pB.β) > 0`: similar triangles + (G1) + Lemma S2.2!
        have hdσ_t₁ : apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁ ≤ 0 := by linarith
        have hdσ_t₁_eq := hdσ_in_ov t₁ ht₁.1.le (by rw [hβmin]; exact ht₁.2.le)
        have hdσ_βB_eq := hdσ_in_ov pB.β pB.hrβ (by rw [hβmin])
        have hslope_pos : 0 < dxA - dxB := by
          have hdiff_eq : (apSigma M pA pB θ₂ pB.β - apSigma M pA pB θ₁ pB.β) -
              (apSigma M pA pB θ₂ t₁ - apSigma M pA pB θ₁ t₁) = (pB.β - t₁) * (dxA - dxB) := by
            rw [hdσ_βB_eq, hdσ_t₁_eq]; ring
          have hpos_lhs : 0 < (pB.β - t₁) * (dxA - dxB) := by linarith
          exact pos_of_mul_pos_right hpos_lhs (sub_pos.mpr ht₁.2).le
        have hdσ_rB_neg : (pB.r - pA.r) * dxA < 0 := by
          have hprod : 0 < (t₁ - pB.r) * (dxA - dxB) := mul_pos (sub_pos.mpr ht₁.1) hslope_pos
          linarith
        have hrAB_lt : pA.r < pB.r := lt_of_le_of_ne hrAB fun heq => by
          rw [heq, sub_self, zero_mul] at hdσ_rB_neg; exact lt_irrefl 0 hdσ_rB_neg
        have hdxA_neg : dxA < 0 := by
          by_contra hge; push Not at hge
          have := mul_nonneg (sub_pos.mpr hrAB_lt).le hge
          linarith
        have hxA1_gt : xA2 < xA1 := by dsimp [dxA] at hdxA_neg; linarith
        have hxA1_pos : 0 < xA1 := lt_trans hxA2_pos hxA1_gt
        have hslope2_neg : xA2 < xB2 := by
          have h1 : (pB.r - pA.r) * xA2 + (t₁ - pB.r) * (xA2 - xB2) ≤ 0 := by dsimp [xA2, xB2]; linarith
          have hpos_r : 0 < (pB.r - pA.r) * xA2 := mul_pos (sub_pos.mpr hrAB_lt) hxA2_pos
          have hneg_prod : (t₁ - pB.r) * (xA2 - xB2) < 0 := by linarith
          by_contra hge; push Not at hge
          have := mul_nonneg (sub_pos.mpr ht₁.1).le (sub_nonneg.mpr hge)
          linarith
        have hσ2_βB_neg : apSigma M pA pB θ₂ pB.β < 0 := by
          have heq : apSigma M pA pB θ₂ pB.β = apSigma M pA pB θ₂ t₁ + (pB.β - t₁) * (xA2 - xB2) := by
            rw [hσ2_βB_eq, hσ2_t₁_eq]; dsimp [xA2, xB2]; ring
          have hneg_p : (pB.β - t₁) * (xA2 - xB2) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht₁.2) (by linarith)
          linarith
        have hσ1_βB_lt : apSigma M pA pB θ₁ pB.β < apSigma M pA pB θ₂ pB.β := by linarith
        -- Ratio inequality at `pB.β` via `t₁ < t₂`!
        have hrat_slope : (xB1 - xA1) / xA1 < (xB2 - xA2) / xA2 := by
          have h1_le : (xB1 - xA1) / xA1 ≤ (pB.r - pA.r) / (t₂ - pB.r) := by
            rw [div_le_div_iff₀ hxA1_pos (sub_pos.mpr ht₂.1)]
            have hσ1_t₂_eq := hσ_in_ov (θ := θ₁) t₂ ht₂.1.le (by rw [hβmin]; exact ht₂.2.le)
            dsimp [xA1, xB1]; linarith
          have h2_ge : (pB.r - pA.r) / (t₁ - pB.r) ≤ (xB2 - xA2) / xA2 := by
            rw [div_le_div_iff₀ (sub_pos.mpr ht₁.1) hxA2_pos]
            dsimp [xA2, xB2]; linarith
          have hmid : (pB.r - pA.r) / (t₂ - pB.r) < (pB.r - pA.r) / (t₁ - pB.r) :=
            div_lt_div_of_pos_left (sub_pos.mpr hrAB_lt) (sub_pos.mpr ht₁.1) (by linarith)
          linarith
        have hrat_βB : (-apSigma M pA pB θ₁ pB.β) / xA1 < (-apSigma M pA pB θ₂ pB.β) / xA2 := by
          have h1 : (-apSigma M pA pB θ₁ pB.β) / xA1 =
              (pB.β - pB.r) * ((xB1 - xA1) / xA1) - (pB.r - pA.r) := by
            rw [hσ_in_ov (θ := θ₁) pB.β pB.hrβ (by rw [hβmin])]
            change -((pB.β - pA.r) * xA1 - (pB.β - pB.r) * xB1) / xA1 = _
            field_simp [hxA1_pos.ne']; ring
          have h2 : (-apSigma M pA pB θ₂ pB.β) / xA2 =
              (pB.β - pB.r) * ((xB2 - xA2) / xA2) - (pB.r - pA.r) := by
            rw [hσ2_βB_eq]
            change -((pB.β - pA.r) * xA2 - (pB.β - pB.r) * xB2) / xA2 = _
            field_simp [hxA2_pos.ne']; ring
          rw [h1, h2]
          have := mul_lt_mul_of_pos_left hrat_slope (sub_pos.mpr hrB_lt_βB)
          linarith
        -- Integrate from `pB.β` to `pA.β`:
        have hσ1_top_sub : apSigma M pA pB θ₁ pA.β - apSigma M pA pB θ₁ pB.β =
            ∫ s in pB.β..pA.β, (xA1 - (effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1)) := by
          rw [apSigma_sub M pA pB θ₁ pB.hβ1 pA.hβ1,
              intervalIntegral.integral_of_le hBA, intervalIntegral.integral_of_le hBA]
          apply MeasureTheory.integral_congr_ae
          have hne : ∀ᵐ s ∂volume, s ≠ pA.β := ae_iff.mpr (by simp)
          change ∀ᵐ s ∂(volume.restrict (Ioc pB.β pA.β)),
            alloc M (apMech pA) (effDist M θ₁ 0) s - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) s =
              xA1 - (effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1)
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hne] with s hsA hmem
          rw [alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans pB.hrβ) hmem.1) (lt_of_le_of_ne hmem.2 hsA),
              alloc_apMech_ge_β M pB _ hmem.1.le]
        have hrat_βA : (-apSigma M pA pB θ₁ pA.β) / xA1 < (-apSigma M pA pB θ₂ pA.β) / xA2 := by
          have h1 : (-apSigma M pA pB θ₁ pA.β) / xA1 = (-apSigma M pA pB θ₁ pB.β) / xA1 +
              ∫ s in pB.β..pA.β, ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) / xA1 - 1) := by
            have hrew : (-apSigma M pA pB θ₁ pA.β) / xA1 - (-apSigma M pA pB θ₁ pB.β) / xA1 =
                -(apSigma M pA pB θ₁ pA.β - apSigma M pA pB θ₁ pB.β) / xA1 := by ring
            rw [← sub_eq_iff_eq_add', hrew, hσ1_top_sub, ← intervalIntegral.integral_neg,
                ← intervalIntegral.integral_div]
            apply intervalIntegral.integral_congr; intro s _; dsimp only
            field_simp [hxA1_pos.ne']; ring
          have h2 : (-apSigma M pA pB θ₂ pA.β) / xA2 = (-apSigma M pA pB θ₂ pB.β) / xA2 +
              ∫ s in pB.β..pA.β, ((effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1) / xA2 - 1) := by
            have hrew : (-apSigma M pA pB θ₂ pA.β) / xA2 - (-apSigma M pA pB θ₂ pB.β) / xA2 =
                -(apSigma M pA pB θ₂ pA.β - apSigma M pA pB θ₂ pB.β) / xA2 := by ring
            rw [← sub_eq_iff_eq_add', hrew, hσ2_top_sub le_rfl hBA le_rfl,
                ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
            apply intervalIntegral.integral_congr; intro s _; dsimp only
            field_simp [hxA2_pos.ne']; ring
          have hint_le : ∫ s in pB.β..pA.β, ((effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) / xA1 - 1) ≤
              ∫ s in pB.β..pA.β, ((effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1) / xA2 - 1) := by
            apply intervalIntegral.integral_mono_on hBA
              ((((((effDist_continuousOn θ₁ (rivalIdx M)).pow _).div_const _).sub continuousOn_const).mono
                (fun _ (hs : _ ∈ Icc pB.β pA.β) => hs.2.trans pA.hβ1)).intervalIntegrable_of_Icc hBA)
              ((((((effDist_continuousOn θ₂ (rivalIdx M)).pow _).div_const _).sub continuousOn_const).mono
                (fun _ (hs : _ ∈ Icc pB.β pA.β) => hs.2.trans pA.hβ1)).intervalIntegrable_of_Icc hBA)
            intro s hs
            have hFB_lt : effDist M θ₁ (rivalIdx M) s < effDist M θ₂ (rivalIdx M) s := by
              have h := hFB_diff s (hs.2.trans pA.hβ1); linarith [hdF_neg_on s hs]
            have hpow_le := pow_le_pow_left₀ (effDist_nonneg θ₁ (rivalIdx M) (hs.2.trans pA.hβ1)) hFB_lt.le (M.n - 1)
            have hdiv : (effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) / xA1 ≤
                (effDist M θ₂ (rivalIdx M) s) ^ (M.n - 1) / xA2 := by
              rw [div_le_div_iff₀ hxA1_pos hxA2_pos]
              have hnn : 0 ≤ (effDist M θ₁ (rivalIdx M) s) ^ (M.n - 1) :=
                pow_nonneg (effDist_nonneg θ₁ (rivalIdx M) (hs.2.trans pA.hβ1)) _
              exact mul_le_mul hpow_le hxA1_gt.le hxA2_pos.le (hnn.trans hpow_le)
            exact sub_le_sub_right hdiv 1
          rw [h1, h2]; linarith
        -- Multiply by (G1) on side A and contradict Lemma S2.2!
        have hy_lt : effDist M θ₁ 0 pA.r < effDist M θ₂ 0 pA.r := by dsimp [a₀] at ha0_pos; linarith
        have hz_lt : effDist M θ₂ 0 pA.β < effDist M θ₁ 0 pA.β := by dsimp [aA] at haA_neg; linarith
        have hG1 := duopoly_poolAvg_div_pow_strictMono M.hn (effDist_nonneg θ₁ 0 pA.hr1)
          hy_lt (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ) hz_lt
        have hσ2_A_neg : apSigma M pA pB θ₂ pA.β < 0 := by
          rcases eq_or_lt_of_le hBA with hBAeq | hBAlt
          · rw [← hBAeq]; exact hσ2_βB_neg
          · exact hσ2_neg_on pA.β ⟨hBAlt, le_rfl⟩
        have hσ1_A_lt : apSigma M pA pB θ₁ pA.β < apSigma M pA pB θ₂ pA.β := by linarith
        have hFA1_pos : 0 < effDist M θ₁ 0 pA.β :=
          lt_of_le_of_lt (effDist_nonneg θ₂ 0 pA.hβ1) (by dsimp [aA] at haA_neg; linarith)
        have hmul : (-apSigma M pA pB θ₁ pA.β) / (effDist M θ₁ 0 pA.β) ^ (M.n - 1) <
            (-apSigma M pA pB θ₂ pA.β) / (effDist M θ₂ 0 pA.β) ^ (M.n - 1) := by
          have h1 : (-apSigma M pA pB θ₁ pA.β) / (effDist M θ₁ 0 pA.β) ^ (M.n - 1) =
              ((-apSigma M pA pB θ₁ pA.β) / xA1) * (xA1 / (effDist M θ₁ 0 pA.β) ^ (M.n - 1)) := by
            field_simp [hxA1_pos.ne', (pow_pos hFA1_pos (M.n - 1)).ne']
          have hFA2_pos : 0 < effDist M θ₂ 0 pA.β :=
            lt_of_lt_of_le (lt_of_le_of_lt (effDist_nonneg θ₁ 0 pA.hr1) (by dsimp [a₀] at ha0_pos; linarith))
              (vs_effDist_monotoneOn θ₂ 0 pA.hr1 pA.hβ1 pA.hrβ)
          have h2 : (-apSigma M pA pB θ₂ pA.β) / (effDist M θ₂ 0 pA.β) ^ (M.n - 1) =
              ((-apSigma M pA pB θ₂ pA.β) / xA2) * (xA2 / (effDist M θ₂ 0 pA.β) ^ (M.n - 1)) := by
            field_simp [hxA2_pos.ne', (pow_pos hFA2_pos (M.n - 1)).ne']
          rw [h1, h2]
          exact mul_lt_mul'' hrat_βA hG1 (div_nonneg (by linarith) hxA1_pos.le)
            (div_nonneg hxA1_pos.le (pow_nonneg hFA1_pos.le _))
        have hpA_lt1 : pA.β < 1 := lt_of_le_of_ne pA.hβ1 fun heq => by
          have : aA = 0 := by dsimp [aA]; rw [heq, vs_effDist_one, vs_effDist_one, sub_self]
          linarith
        have htop_rat := duopoly_ap_top_ratio_mono M hm pA pB h1 h2 (by rw [hβmax]; exact hpA_lt1)
          (by rw [hβmax]; exact hσ1_A_lt) (by rw [hβmax]; exact hσ2_A_neg.le)
          (by rw [hβmax]; dsimp [aA] at haA_neg; linarith)
        rw [hβmax] at htop_rat
        linarith
  · -- ========== CASE 2: `pA.β < pB.β` ==========
    have hnorm2 : 0 < a₀ ∨ (a₀ = 0 ∧ (0 < aA ∨ (aA = 0 ∧ 0 < aB))) := by
      rcases hnorm with h | ⟨_, hBA', _⟩ | ⟨h0, _, hrest⟩
      · exact Or.inl h
      · linarith
      · exact Or.inr ⟨h0, hrest⟩
    exact duopoly_ap_endpoints_case2 M hm pA pB h1 h2 hrAB hdisj hAB hdF_rB hnorm2

/-- **Theorem S2.4 (`thm_duopoly_ap_unique`)**: Essential uniqueness of sequentially rational
continuations for ANY duopoly asking-price pair `(p₁, p₂)` with `min p₁.r p₂.r < 1`.
Every two SR continuations induce:
1. Identical endpoint values `effDist` at `p₁.r, p₁.β, p₂.r, p₂.β` and identical pool averages,
2. Identical `effDist` on `[min p₁.r p₂.r, max p₁.r p₂.r]` and `[min p₁.β p₂.β, 1]`
   (and on ALL of `[min p₁.r p₂.r, 1]` whenever `p₁.r ≠ p₂.r` or the pool averages differ!),
3. Identical `alloc` for all `v ≤ 1`, identical `surplus` and `payment` for all `v ∈ [0, 1]`,
   and identical `sellerRev` for both sellers. -/
theorem thm_duopoly_ap_unique (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm p₁ p₂) θ')
    (_hr_lt1 : min p₁.r p₂.r < 1) :
    (∀ j : Fin M.m,
      effDist M θ' j p₁.r = effDist M θ j p₁.r ∧
      effDist M θ' j p₁.β = effDist M θ j p₁.β ∧
      effDist M θ' j p₂.r = effDist M θ j p₂.r ∧
      effDist M θ' j p₂.β = effDist M θ j p₂.β) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.β p₂.β) 1, effDist M θ' j v = effDist M θ j v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.r p₂.r) (max p₁.r p₂.r), effDist M θ' j v = effDist M θ j v) ∧
    ((p₁.r ≠ p₂.r ∨
      poolAvg M.n (effDist M θ 0 p₁.r) (effDist M θ 0 p₁.β) ≠
        poolAvg M.n (effDist M θ (rivalIdx M) p₂.r) (effDist M θ (rivalIdx M) p₂.β)) →
      ∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.r p₂.r) 1, effDist M θ' j v = effDist M θ j v) ∧
    (∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        alloc M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v ∧
      payment M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        payment M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v) ∧
    (∀ j : Fin M.m,
      sellerRev M (duopolyAPProfile M hm p₁ p₂ j) θ' j =
        sellerRev M (duopolyAPProfile M hm p₁ p₂ j) θ j) := by
  -- Helper for `pA.r ≤ pB.r`
  have hordered : ∀ (pA pB : APParam) (θ₁ θ₂ : VisitStrategy M),
      IsSR M (duopolyAPProfile M hm pA pB) θ₁ →
      IsSR M (duopolyAPProfile M hm pA pB) θ₂ →
      pA.r ≤ pB.r →
      (effDist M θ₂ 0 pA.r = effDist M θ₁ 0 pA.r ∧
       effDist M θ₂ 0 pA.β = effDist M θ₁ 0 pA.β ∧
       effDist M θ₂ 0 pB.r = effDist M θ₁ 0 pB.r ∧
       effDist M θ₂ 0 pB.β = effDist M θ₁ 0 pB.β) ∧
      (∀ v ∈ Icc (min pA.β pB.β) 1, effDist M θ₂ 0 v = effDist M θ₁ 0 v) ∧
      (∀ v ∈ Icc pA.r pB.r, effDist M θ₂ 0 v = effDist M θ₁ 0 v) := by
    intro pA pB θ₁ θ₂ h1 h2 hrAB
    obtain ⟨hrA, hβA, hrB, hβB⟩ := duopoly_ap_endpoints_eq_of_le M hm pA pB h1 h2 hrAB
    have hlow : ∀ v ∈ Icc pA.r pB.r, effDist M θ₂ 0 v = effDist M θ₁ 0 v := fun v hv => by
      have c1 := duopoly_ap_capture_below_rB M hm pA pB h1 hrAB v hv
      have c2 := duopoly_ap_capture_below_rB M hm pA pB h2 hrAB v hv
      linarith
    -- Pool averages equal
    have hFB_eq : ∀ {v : ℝ}, v ≤ 1 → effDist M θ₂ 0 v = effDist M θ₁ 0 v →
        effDist M θ₂ (rivalIdx M) v = effDist M θ₁ (rivalIdx M) v := fun hv heq => by
      have s1 := duopoly_effDist_sum M hm θ₁ hv
      have s2 := duopoly_effDist_sum M hm θ₂ hv
      linarith
    have hxA_eq : poolAvg M.n (effDist M θ₂ 0 pA.r) (effDist M θ₂ 0 pA.β) =
        poolAvg M.n (effDist M θ₁ 0 pA.r) (effDist M θ₁ 0 pA.β) := by rw [hrA, hβA]
    have hxB_eq : poolAvg M.n (effDist M θ₂ (rivalIdx M) pB.r) (effDist M θ₂ (rivalIdx M) pB.β) =
        poolAvg M.n (effDist M θ₁ (rivalIdx M) pB.r) (effDist M θ₁ (rivalIdx M) pB.β) := by
      rw [hFB_eq pB.hr1 hrB, hFB_eq pB.hβ1 hβB]
    -- Show `dσ(min pA.β pB.β) = 0` and `dF(min pA.β pB.β) = 0`
    set βmin := min pA.β pB.β
    set βmax := max pA.β pB.β
    have hβmin_1 : βmin ≤ 1 := (min_le_left _ _).trans pA.hβ1
    have hβmax_1 : βmax ≤ 1 := max_le pA.hβ1 pB.hβ1
    have hdF_βmin : effDist M θ₂ 0 βmin = effDist M θ₁ 0 βmin := by
      rcases le_total pA.β pB.β with h | h
      · rw [show βmin = pA.β from min_eq_left h]; exact hβA
      · rw [show βmin = pB.β from min_eq_right h]; exact hβB
    have hdσ_βmin : apSigma M pA pB θ₂ βmin = apSigma M pA pB θ₁ βmin := by
      rcases le_total pA.β pB.r with hdisj | hov
      · have hβeq : βmin = pA.β := min_eq_left (hdisj.trans pB.hrβ)
        rw [hβeq]
        unfold apSigma
        rw [surplus_zero_of_le_r M (apMech pB) _ pA.hβ0 (by rw [apMech_r]; exact hdisj),
            surplus_zero_of_le_r M (apMech pB) _ pA.hβ0 (by rw [apMech_r]; exact hdisj),
            surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ₂ 0) (fun _ h => effDist_nonneg θ₂ 0 h) pA.hrβ le_rfl,
            surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ₁ 0) (fun _ h => effDist_nonneg θ₁ 0 h) pA.hrβ le_rfl,
            hxA_eq]
      · have hrB_le_βmin : pB.r ≤ βmin := le_min hov pB.hrβ
        unfold apSigma
        rw [surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ₂ 0) (fun _ h => effDist_nonneg θ₂ 0 h)
              (hrAB.trans hrB_le_βmin) (min_le_left _ _),
            surplus_apMech_in_pool M pA _ (vs_effDist_monotoneOn θ₁ 0) (fun _ h => effDist_nonneg θ₁ 0 h)
              (hrAB.trans hrB_le_βmin) (min_le_left _ _),
            surplus_apMech_in_pool M pB _ (vs_effDist_monotoneOn θ₂ (rivalIdx M))
              (fun _ h => effDist_nonneg θ₂ (rivalIdx M) h) hrB_le_βmin (min_le_right _ _),
            surplus_apMech_in_pool M pB _ (vs_effDist_monotoneOn θ₁ (rivalIdx M))
              (fun _ h => effDist_nonneg θ₁ (rivalIdx M) h) hrB_le_βmin (min_le_right _ _),
            hxA_eq, hxB_eq]
    -- Show `dF = 0` on `[βmin, βmax]` and `Ψ(βmax) = 0` via `duopoly_ap_psi_sub_ge`!
    have hpsi_top := duopoly_ap_psi_top_le_zero M hm pA pB h1 h2
    have hmid_eq : ∀ v ∈ Icc βmin βmax, effDist M θ₂ 0 v = effDist M θ₁ 0 v := by
      have hpsi_ge := duopoly_ap_psi_sub_ge M hm pA pB h1 h2 (min_le_max : βmin ≤ βmax) hβmax_1
      rw [hdF_βmin, sub_self, zero_mul, sub_zero] at hpsi_ge
      let φ : ℝ → ℝ := fun t =>
        (effDist M θ₂ 0 t - effDist M θ₁ 0 t) *
          (if pA.β ≤ pB.β then (effDist M θ₂ 0 t) ^ (M.n - 1) - (effDist M θ₁ 0 t) ^ (M.n - 1)
           else (effDist M θ₁ (rivalIdx M) t) ^ (M.n - 1) - (effDist M θ₂ (rivalIdx M) t) ^ (M.n - 1))
      have hint_eq : ∫ t in βmin..βmax, (effDist M θ₂ 0 t - effDist M θ₁ 0 t) *
            ((alloc M (apMech pA) (effDist M θ₂ 0) t - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) t) -
             (alloc M (apMech pA) (effDist M θ₁ 0) t - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) t)) =
          ∫ t in βmin..βmax, φ t := by
        rw [intervalIntegral.integral_of_le (min_le_max : βmin ≤ βmax),
            intervalIntegral.integral_of_le (min_le_max : βmin ≤ βmax)]
        apply MeasureTheory.integral_congr_ae
        have hne : ∀ᵐ t ∂volume, t ≠ βmax := ae_iff.mpr (by simp)
        have hne_rB : ∀ᵐ t ∂volume, t ≠ pB.r := ae_iff.mpr (by simp)
        change ∀ᵐ t ∂(volume.restrict (Ioc βmin βmax)),
          (effDist M θ₂ 0 t - effDist M θ₁ 0 t) *
            ((alloc M (apMech pA) (effDist M θ₂ 0) t - alloc M (apMech pB) (effDist M θ₂ (rivalIdx M)) t) -
             (alloc M (apMech pA) (effDist M θ₁ 0) t - alloc M (apMech pB) (effDist M θ₁ (rivalIdx M)) t)) = φ t
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne, hne_rB] with t htne htne_rB hmem
        have ht_lt : t < βmax := lt_of_le_of_ne hmem.2 htne
        dsimp only [φ]
        split_ifs with hAB
        · have hβmin_eq : βmin = pA.β := min_eq_left hAB
          have hβmax_eq : βmax = pB.β := max_eq_right hAB
          rw [hβmin_eq] at hmem; rw [hβmax_eq] at ht_lt
          rw [alloc_apMech_ge_β M pA _ hmem.1.le, alloc_apMech_ge_β M pA _ hmem.1.le]
          by_cases htBr : t < pB.r
          · rw [alloc_apMech_lt_r M pB _ htBr, alloc_apMech_lt_r M pB _ htBr]; ring
          · have hrB_lt : pB.r < t := lt_of_le_of_ne (le_of_not_gt htBr) htne_rB.symm
            rw [alloc_apMech_in_pool M pB _ hrB_lt ht_lt,
                alloc_apMech_in_pool M pB _ hrB_lt ht_lt, hxB_eq]; ring
        · push Not at hAB
          have hβmin_eq : βmin = pB.β := min_eq_right hAB.le
          have hβmax_eq : βmax = pA.β := max_eq_left hAB.le
          rw [hβmin_eq] at hmem; rw [hβmax_eq] at ht_lt
          rw [alloc_apMech_ge_β M pB _ hmem.1.le, alloc_apMech_ge_β M pB _ hmem.1.le,
              alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans pB.hrβ) hmem.1) ht_lt,
              alloc_apMech_in_pool M pA _ (lt_of_le_of_lt (hrAB.trans pB.hrβ) hmem.1) ht_lt, hxA_eq]; ring
      rw [hint_eq] at hpsi_ge
      have hφ_cont : ContinuousOn φ (Icc βmin βmax) := by
        dsimp only [φ]
        split_ifs
        · exact (((effDist_continuousOn θ₂ 0).sub (effDist_continuousOn θ₁ 0)).mul
            (((effDist_continuousOn θ₂ 0).pow _).sub ((effDist_continuousOn θ₁ 0).pow _))).mono
            (fun _ ht => ht.2.trans hβmax_1)
        · exact (((effDist_continuousOn θ₂ 0).sub (effDist_continuousOn θ₁ 0)).mul
            (((effDist_continuousOn θ₁ (rivalIdx M)).pow _).sub
             ((effDist_continuousOn θ₂ (rivalIdx M)).pow _))).mono
            (fun _ ht => ht.2.trans hβmax_1)
      have hφ_nn : ∀ t ∈ Icc βmin βmax, 0 ≤ φ t := fun t ht => by
        dsimp only [φ]
        have s1 := duopoly_effDist_sum M hm θ₁ (ht.2.trans hβmax_1)
        have s2 := duopoly_effDist_sum M hm θ₂ (ht.2.trans hβmax_1)
        split_ifs
        · rcases le_total (effDist M θ₁ 0 t) (effDist M θ₂ 0 t) with hle | hle
          · exact mul_nonneg (sub_nonneg.mpr hle)
              (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ₁ 0 (ht.2.trans hβmax_1)) hle _))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
              (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ₂ 0 (ht.2.trans hβmax_1)) hle _))
        · have heq : effDist M θ₂ 0 t - effDist M θ₁ 0 t =
              effDist M θ₁ (rivalIdx M) t - effDist M θ₂ (rivalIdx M) t := by linarith
          rw [heq]
          rcases le_total (effDist M θ₂ (rivalIdx M) t) (effDist M θ₁ (rivalIdx M) t) with hle | hle
          · exact mul_nonneg (sub_nonneg.mpr hle)
              (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ₂ (rivalIdx M) (ht.2.trans hβmax_1)) hle _))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
              (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ₁ (rivalIdx M) (ht.2.trans hβmax_1)) hle _))
      intro v hv
      by_contra hne
      have hβlt : βmin < βmax := lt_of_le_of_ne (min_le_max : βmin ≤ βmax) fun heq => by
        have hveq : v = βmin := le_antisymm (hv.2.trans heq.symm.le) hv.1
        rw [hveq] at hne; exact hne hdF_βmin
      have hφ_pos : 0 < φ v := by
        dsimp only [φ]
        have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
        have s1 := duopoly_effDist_sum M hm θ₁ (hv.2.trans hβmax_1)
        have s2 := duopoly_effDist_sum M hm θ₂ (hv.2.trans hβmax_1)
        split_ifs
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
              (sub_neg.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ₂ 0 (hv.2.trans hβmax_1)) hn1))
          · exact mul_pos (sub_pos.mpr hgt)
              (sub_pos.mpr (pow_lt_pow_left₀ hgt (effDist_nonneg θ₁ 0 (hv.2.trans hβmax_1)) hn1))
        · have heq : effDist M θ₂ 0 v - effDist M θ₁ 0 v =
              effDist M θ₁ (rivalIdx M) v - effDist M θ₂ (rivalIdx M) v := by linarith
          rw [heq]
          have hneB : effDist M θ₁ (rivalIdx M) v ≠ effDist M θ₂ (rivalIdx M) v := by
            intro h; apply hne; linarith
          rcases lt_or_gt_of_ne hneB with hlt | hgt
          · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
              (sub_neg.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ₁ (rivalIdx M) (hv.2.trans hβmax_1)) hn1))
          · exact mul_pos (sub_pos.mpr hgt)
              (sub_pos.mpr (pow_lt_pow_left₀ hgt (effDist_nonneg θ₂ (rivalIdx M) (hv.2.trans hβmax_1)) hn1))
      have hint_pos := intervalIntegral.integral_pos hβlt hφ_cont
        (fun t ht => hφ_nn t ⟨ht.1.le, ht.2⟩) ⟨v, hv, hφ_pos⟩
      linarith [hpsi_top.1]
    have htop_eq : ∀ v ∈ Icc βmax 1, effDist M θ₂ 0 v = effDist M θ₁ 0 v := fun v hv => by
      by_contra hne
      have hψ_lt := hpsi_top.2 ⟨v, hv, hne⟩
      have hdF_max : effDist M θ₂ 0 βmax = effDist M θ₁ 0 βmax := hmid_eq βmax ⟨min_le_max, le_rfl⟩
      rw [hdF_max, sub_self, zero_mul] at hψ_lt
      exact lt_irrefl 0 hψ_lt
    refine ⟨⟨hrA, hβA, hrB, hβB⟩, fun v hv => ?_, hlow⟩
    rcases le_or_gt v βmax with hle | hgt
    · exact hmid_eq v ⟨hv.1, hle⟩
    · exact htop_eq v ⟨hgt.le, hv.2⟩
  -- Deduce symmetric result for arbitrary `(p₁, p₂)` via `swapVisit`!
  have hbase :
      (effDist M θ' 0 p₁.r = effDist M θ 0 p₁.r ∧
       effDist M θ' 0 p₁.β = effDist M θ 0 p₁.β ∧
       effDist M θ' 0 p₂.r = effDist M θ 0 p₂.r ∧
       effDist M θ' 0 p₂.β = effDist M θ 0 p₂.β) ∧
      (∀ v ∈ Icc (min p₁.β p₂.β) 1, effDist M θ' 0 v = effDist M θ 0 v) ∧
      (∀ v ∈ Icc (min p₁.r p₂.r) (max p₁.r p₂.r), effDist M θ' 0 v = effDist M θ 0 v) := by
    rcases le_total p₁.r p₂.r with h12 | h21
    · obtain ⟨h1, h2, h3⟩ := hordered p₁ p₂ θ θ' hSR hSR' h12
      rw [min_eq_left h12, max_eq_right h12]
      exact ⟨h1, h2, h3⟩
    · obtain ⟨⟨hr2, hβ2, hr1, hβ1⟩, htop, hlow⟩ := hordered p₂ p₁ (swapVisit M hm θ) (swapVisit M hm θ')
        (isSR_swapVisit M hm p₁ p₂ hSR) (isSR_swapVisit M hm p₁ p₂ hSR') h21
      have hconv : ∀ {v : ℝ}, v ≤ 1 →
          effDist M (swapVisit M hm θ') 0 v = effDist M (swapVisit M hm θ) 0 v →
          effDist M θ' 0 v = effDist M θ 0 v := fun hv heq => by
        rw [effDist_swapVisit_zero, effDist_swapVisit_zero] at heq
        have s1 := duopoly_effDist_sum M hm θ hv
        have s2 := duopoly_effDist_sum M hm θ' hv
        linarith
      rw [min_eq_right h21, max_eq_left h21]
      exact ⟨⟨hconv p₁.hr1 hr1, hconv p₁.hβ1 hβ1, hconv p₂.hr1 hr2, hconv p₂.hβ1 hβ2⟩,
        fun v hv => hconv hv.2 (htop v ⟨by rw [min_comm]; exact hv.1, hv.2⟩),
        fun v hv => hconv (hv.2.trans p₁.hr1) (hlow v hv)⟩
  obtain ⟨⟨hr1, hβ1, hr2, hβ2⟩, htop0, hlow0⟩ := hbase
  have hlift : ∀ {v : ℝ}, v ≤ 1 → effDist M θ' 0 v = effDist M θ 0 v →
      ∀ j : Fin M.m, effDist M θ' j v = effDist M θ j v := fun hv heq j => by
    rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
    · exact heq
    · have s1 := duopoly_effDist_sum M hm θ hv
      have s2 := duopoly_effDist_sum M hm θ' hv
      linarith
  have hpart1 : ∀ j : Fin M.m,
      effDist M θ' j p₁.r = effDist M θ j p₁.r ∧
      effDist M θ' j p₁.β = effDist M θ j p₁.β ∧
      effDist M θ' j p₂.r = effDist M θ j p₂.r ∧
      effDist M θ' j p₂.β = effDist M θ j p₂.β := fun j =>
    ⟨hlift p₁.hr1 hr1 j, hlift p₁.hβ1 hβ1 j, hlift p₂.hr1 hr2 j, hlift p₂.hβ1 hβ2 j⟩
  have hpart2 : ∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.β p₂.β) 1, effDist M θ' j v = effDist M θ j v :=
    fun j v hv => hlift hv.2 (htop0 v hv) j
  have hpart3 : ∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.r p₂.r) (max p₁.r p₂.r),
      effDist M θ' j v = effDist M θ j v :=
    fun j v hv => hlift (hv.2.trans (max_le p₁.hr1 p₂.hr1)) (hlow0 v hv) j
  -- Part 4: full uniqueness on `[min p₁.r p₂.r, 1]` when `p₁.r ≠ p₂.r ∨ x₁ ≠ x₂`
  have hpart4 : (p₁.r ≠ p₂.r ∨
      poolAvg M.n (effDist M θ 0 p₁.r) (effDist M θ 0 p₁.β) ≠
        poolAvg M.n (effDist M θ (rivalIdx M) p₂.r) (effDist M θ (rivalIdx M) p₂.β)) →
      ∀ j : Fin M.m, ∀ v ∈ Icc (min p₁.r p₂.r) 1, effDist M θ' j v = effDist M θ j v := by
    intro hcond j v hv
    apply hlift hv.2 _ j
    rcases le_or_gt v (max p₁.r p₂.r) with hle | hgt
    · exact hlow0 v ⟨hv.1, hle⟩
    · rcases le_or_gt (min p₁.β p₂.β) v with hge | hlt
      · exact htop0 v ⟨hge, hv.2⟩
      · -- `max p₁.r p₂.r < v < min p₁.β p₂.β`
        set rmax := max p₁.r p₂.r
        set βmin := min p₁.β p₂.β
        have hrmax_lt : rmax < βmin := lt_trans hgt hlt
        set x1 := poolAvg M.n (effDist M θ 0 p₁.r) (effDist M θ 0 p₁.β)
        set x2 := poolAvg M.n (effDist M θ (rivalIdx M) p₂.r) (effDist M θ (rivalIdx M) p₂.β)
        have hx1' : poolAvg M.n (effDist M θ' 0 p₁.r) (effDist M θ' 0 p₁.β) = x1 := by rw [hr1, hβ1]
        have hx2' : poolAvg M.n (effDist M θ' (rivalIdx M) p₂.r) (effDist M θ' (rivalIdx M) p₂.β) = x2 := by
          rw [(hpart1 (rivalIdx M)).2.2.1, (hpart1 (rivalIdx M)).2.2.2]
        have hσ_eq : ∀ (θ₀ : VisitStrategy M),
            poolAvg M.n (effDist M θ₀ 0 p₁.r) (effDist M θ₀ 0 p₁.β) = x1 →
            poolAvg M.n (effDist M θ₀ (rivalIdx M) p₂.r) (effDist M θ₀ (rivalIdx M) p₂.β) = x2 →
            ∀ t ∈ Icc rmax βmin, apSigma M p₁ p₂ θ₀ t = (t - p₁.r) * x1 - (t - p₂.r) * x2 := by
          intro θ₀ h1x h2x t ht
          unfold apSigma
          rw [surplus_apMech_in_pool M p₁ _ (vs_effDist_monotoneOn θ₀ 0) (fun _ h => effDist_nonneg θ₀ 0 h)
                ((le_max_left _ _).trans ht.1) (ht.2.trans (min_le_left _ _)),
              surplus_apMech_in_pool M p₂ _ (vs_effDist_monotoneOn θ₀ (rivalIdx M))
                (fun _ h => effDist_nonneg θ₀ (rivalIdx M) h)
                ((le_max_right _ _).trans ht.1) (ht.2.trans (min_le_right _ _)), h1x, h2x]
        rcases le_or_gt βmin M.a with hβa | hMa_lt_βmin
        · have hv_le_a : v ≤ M.a := hlt.le.trans hβa
          rw [effDist_const_below_a θ' 0 hv_le_a, effDist_const_below_a θ 0 hv_le_a,
              ← effDist_const_below_a θ' 0 hβa, ← effDist_const_below_a θ 0 hβa]
          exact htop0 βmin ⟨le_rfl, (min_le_left _ _).trans p₁.hβ1⟩
        · -- `σ` is non-constant or nonzero affine on `[rmax, βmin]`: at most one root `c`!
          have hrmax_eq : effDist M θ' 0 rmax = effDist M θ 0 rmax :=
            hlow0 rmax ⟨min_le_max, le_rfl⟩
          have hβmin_1 : βmin ≤ 1 := (min_le_left _ _).trans p₁.hβ1
          rcases eq_or_ne x1 x2 with hx_eq | hx_ne
          · -- `x1 = x2`, so `p₁.r ≠ p₂.r`, and `x1 > 0` (since `M.a < βmin ≤ p₁.β`)!
            have hr_ne : p₁.r ≠ p₂.r := hcond.resolve_right (not_not.mpr hx_eq)
            have hFβ_pos : 0 < M.F βmin := by
              rw [← M.hF_a]
              exact M.F_strictMonoOn ⟨le_rfl, M.ha1.le⟩ ⟨hMa_lt_βmin.le, hβmin_1⟩ hMa_lt_βmin
            have hx1_pos : 0 < x1 := by
              have hFA_pos : 0 < effDist M θ 0 p₁.β :=
                lt_of_lt_of_le (lt_of_lt_of_le hFβ_pos (M.F_monotoneOn_Iic hβmin_1 p₁.hβ1 (min_le_left _ _)))
                  (vs_effDist_mem_Icc θ 0 p₁.hβ1).1
              dsimp only [x1]
              rw [poolAvg_eq_sum M.n (by have := M.hn; omega)]
              apply div_pos _ M.n_pos_real
              have h0 := Finset.single_le_sum (f := fun k =>
                  (effDist M θ 0 p₁.r) ^ k * (effDist M θ 0 p₁.β) ^ (M.n - 1 - k))
                (fun k _ => mul_nonneg (pow_nonneg (effDist_nonneg θ 0 p₁.hr1) _)
                  (pow_nonneg (effDist_nonneg θ 0 p₁.hβ1) _))
                (Finset.mem_range.mpr (by have := M.hn; omega : 0 < M.n))
              exact lt_of_lt_of_le (pow_pos hFA_pos _) (by simpa using h0)
            rcases lt_or_gt_of_ne hr_ne with h12 | h21
            · have h1 := duopoly_ap_effDist_full_of_sigma_pos M hm p₁ p₂ hSR hgt.le hv.2
                (fun t ht => by
                  rw [hσ_eq θ rfl rfl t ⟨ht.1.le, ht.2.le.trans hlt.le⟩, hx_eq]
                  have : (t - p₁.r) * x2 - (t - p₂.r) * x2 = (p₂.r - p₁.r) * x2 := by ring
                  rw [this, ← hx_eq]; exact mul_pos (sub_pos.mpr h12) hx1_pos)
              have h2 := duopoly_ap_effDist_full_of_sigma_pos M hm p₁ p₂ hSR' hgt.le hv.2
                (fun t ht => by
                  rw [hσ_eq θ' hx1' hx2' t ⟨ht.1.le, ht.2.le.trans hlt.le⟩, hx_eq]
                  have : (t - p₁.r) * x2 - (t - p₂.r) * x2 = (p₂.r - p₁.r) * x2 := by ring
                  rw [this, ← hx_eq]; exact mul_pos (sub_pos.mpr h12) hx1_pos)
              linarith
            · have h1 := duopoly_ap_effDist_const_of_sigma_neg M hm p₁ p₂ hSR hgt.le hv.2
                (fun t ht => by
                  rw [hσ_eq θ rfl rfl t ⟨ht.1.le, ht.2.le.trans hlt.le⟩, hx_eq]
                  have : (t - p₁.r) * x2 - (t - p₂.r) * x2 = (p₂.r - p₁.r) * x2 := by ring
                  rw [this, ← hx_eq]; nlinarith [sub_neg.mpr h21])
              have h2 := duopoly_ap_effDist_const_of_sigma_neg M hm p₁ p₂ hSR' hgt.le hv.2
                (fun t ht => by
                  rw [hσ_eq θ' hx1' hx2' t ⟨ht.1.le, ht.2.le.trans hlt.le⟩, hx_eq]
                  have : (t - p₁.r) * x2 - (t - p₂.r) * x2 = (p₂.r - p₁.r) * x2 := by ring
                  rw [this, ← hx_eq]; nlinarith [sub_neg.mpr h21])
              linarith
          · -- `x1 ≠ x2`: unique zero `c = (p₁.r * x1 - p₂.r * x2) / (x1 - x2)`!
            set c := (p₁.r * x1 - p₂.r * x2) / (x1 - x2)
            have hlin : ∀ t, (t - p₁.r) * x1 - (t - p₂.r) * x2 = (t - c) * (x1 - x2) := fun t => by
              dsimp [c]; field_simp [sub_ne_zero.mpr hx_ne]; ring
            -- On `[rmax, min (max c rmax) βmin]` and `[min (max c rmax) βmin, βmin]`, `σ` has constant strict sign!
            set c_cl := min (max c rmax) βmin
            have hrc : rmax ≤ c_cl := le_min (le_max_right _ _) hrmax_lt.le
            have hcβ : c_cl ≤ βmin := min_le_right _ _
            have hseg_eq : ∀ (a b : ℝ), rmax ≤ a → a ≤ b → b ≤ βmin →
                (∀ t ∈ Ioo a b, (t - c) * (x1 - x2) ≠ 0) →
                (effDist M θ' 0 b - effDist M θ' 0 a = effDist M θ 0 b - effDist M θ 0 a) := by
              intro a b hra hab hbβ hne
              rcases eq_or_lt_of_le hab with rfl | hlt_ab
              · simp
              · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
                rcases lt_or_gt_of_ne (hne ((a + b) / 2) hmid) with hneg | hpos
                · have hall_neg : ∀ t ∈ Ioo a b, (t - c) * (x1 - x2) < 0 := fun t ht => by
                    by_contra hge; push Not at hge
                    have hpos_t : 0 < (t - c) * (x1 - x2) := lt_of_le_of_ne hge (hne t ht).symm
                    have hc_mem : c ∈ Ioo a b := by
                      rcases lt_or_gt_of_ne hx_ne with h12 | h21
                      · have h1 : 0 < (a + b) / 2 - c := by nlinarith only [hneg, h12]
                        have h2 : t - c < 0 := by nlinarith only [hpos_t, h12]
                        exact ⟨by linarith [ht.1], by linarith [hmid.2]⟩
                      · have h1 : (a + b) / 2 - c < 0 := by nlinarith only [hneg, h21]
                        have h2 : 0 < t - c := by nlinarith only [hpos_t, h21]
                        exact ⟨by linarith [hmid.1], by linarith [ht.2]⟩
                    exact hne c hc_mem (by ring)
                  have c1 := duopoly_ap_effDist_const_of_sigma_neg M hm p₁ p₂ hSR hab (hbβ.trans hβmin_1)
                    (fun t ht => by rw [hσ_eq θ rfl rfl t ⟨hra.trans ht.1.le, ht.2.le.trans hbβ⟩, hlin]; exact hall_neg t ht)
                  have c2 := duopoly_ap_effDist_const_of_sigma_neg M hm p₁ p₂ hSR' hab (hbβ.trans hβmin_1)
                    (fun t ht => by rw [hσ_eq θ' hx1' hx2' t ⟨hra.trans ht.1.le, ht.2.le.trans hbβ⟩, hlin]; exact hall_neg t ht)
                  linarith
                · have hall_pos : ∀ t ∈ Ioo a b, 0 < (t - c) * (x1 - x2) := fun t ht => by
                    by_contra hle; push Not at hle
                    have hneg_t : (t - c) * (x1 - x2) < 0 := lt_of_le_of_ne hle (hne t ht)
                    have hc_mem : c ∈ Ioo a b := by
                      rcases lt_or_gt_of_ne hx_ne with h12 | h21
                      · have h1 : (a + b) / 2 - c < 0 := by nlinarith only [hpos, h12]
                        have h2 : 0 < t - c := by nlinarith only [hneg_t, h12]
                        exact ⟨by linarith [hmid.1], by linarith [ht.2]⟩
                      · have h1 : 0 < (a + b) / 2 - c := by nlinarith only [hpos, h21]
                        have h2 : t - c < 0 := by nlinarith only [hneg_t, h21]
                        exact ⟨by linarith [ht.1], by linarith [hmid.2]⟩
                    exact hne c hc_mem (by ring)
                  have c1 := duopoly_ap_effDist_full_of_sigma_pos M hm p₁ p₂ hSR hab (hbβ.trans hβmin_1)
                    (fun t ht => by rw [hσ_eq θ rfl rfl t ⟨hra.trans ht.1.le, ht.2.le.trans hbβ⟩, hlin]; exact hall_pos t ht)
                  have c2 := duopoly_ap_effDist_full_of_sigma_pos M hm p₁ p₂ hSR' hab (hbβ.trans hβmin_1)
                    (fun t ht => by rw [hσ_eq θ' hx1' hx2' t ⟨hra.trans ht.1.le, ht.2.le.trans hbβ⟩, hlin]; exact hall_pos t ht)
                  linarith
            rcases le_or_gt v c_cl with hvc | hcv
            · have hne : ∀ t ∈ Ioo rmax v, (t - c) * (x1 - x2) ≠ 0 := fun t ht =>
                mul_ne_zero (sub_ne_zero.mpr (by
                  have hlt_ccl : t < c_cl := lt_of_lt_of_le ht.2 hvc
                  have hlt_max : t < max c rmax := lt_of_lt_of_le hlt_ccl (min_le_left _ _)
                  rcases max_cases c rmax with ⟨hm', _⟩ | ⟨hm', _⟩
                  · rw [hm'] at hlt_max; exact hlt_max.ne
                  · rw [hm'] at hlt_max; exact absurd hlt_max (not_lt.mpr ht.1.le))) (sub_ne_zero.mpr hx_ne)
              have h := hseg_eq rmax v le_rfl hgt.le hlt.le hne
              linarith
            · have hβ_eq : effDist M θ' 0 βmin = effDist M θ 0 βmin := htop0 βmin ⟨le_rfl, hβmin_1⟩
              have hne : ∀ t ∈ Ioo v βmin, (t - c) * (x1 - x2) ≠ 0 := fun t ht =>
                mul_ne_zero (sub_ne_zero.mpr (by
                  have hgt_ccl : c_cl < t := lt_trans hcv ht.1
                  have hlt_β : c_cl < βmin := lt_trans hcv hlt
                  have hcc_eq : c_cl = max c rmax := min_eq_left (by
                    by_contra hgt'; push Not at hgt'; dsimp [c_cl] at hlt_β
                    rw [min_eq_right hgt'.le] at hlt_β; exact lt_irrefl _ hlt_β)
                  have hlt_c : c < t := lt_of_le_of_lt (le_max_left c rmax) (by rwa [← hcc_eq])
                  exact hlt_c.ne')) (sub_ne_zero.mpr hx_ne)
              have h := hseg_eq v βmin hgt.le hlt.le le_rfl hne
              linarith
  -- Part 5: `alloc` equal for ALL `v ≤ 1`!
  have hpart5 : ∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        alloc M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v := by
    intro j v hv
    have halloc_p : ∀ (p : APParam),
        effDist M θ' j p.r = effDist M θ j p.r →
        effDist M θ' j p.β = effDist M θ j p.β →
        (∀ u ∈ Icc p.β 1, effDist M θ' j u = effDist M θ j u) →
        alloc M (apMech p) (effDist M θ' j) v = alloc M (apMech p) (effDist M θ j) v := by
      intro p hpr hpβ htop_p
      rcases lt_trichotomy v p.r with hlt | rfl | hgt
      · rw [alloc_apMech_lt_r M p _ hlt, alloc_apMech_lt_r M p _ hlt]
      · rw [alloc_apMech_at_r, alloc_apMech_at_r, hpr]
      · rcases lt_or_ge v p.β with hltβ | hgeβ
        · rw [alloc_apMech_in_pool M p _ hgt hltβ, alloc_apMech_in_pool M p _ hgt hltβ, hpr, hpβ]
        · rw [alloc_apMech_ge_β M p _ hgeβ, alloc_apMech_ge_β M p _ hgeβ, htop_p v ⟨hgeβ, hv⟩]
    rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
    · dsimp only [duopolyAPProfile]; simp only [ite_true]
      exact halloc_p p₁ (hpart1 0).1 (hpart1 0).2.1
        (fun u hu => hpart2 0 u ⟨(min_le_left _ _).trans hu.1, hu.2⟩)
    · dsimp only [duopolyAPProfile]
      simp only [ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
      exact halloc_p p₂ (hpart1 (rivalIdx M)).2.2.1 (hpart1 (rivalIdx M)).2.2.2
        (fun u hu => hpart2 (rivalIdx M) u ⟨(min_le_right _ _).trans hu.1, hu.2⟩)
  -- Part 6: `surplus` and `payment` equal for ALL `v ∈ [0, 1]`
  have hpart6 : ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v ∧
      payment M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        payment M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v := by
    intro j v hv
    have hs : surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ' j) v =
        surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v := by
      unfold surplus
      apply intervalIntegral.integral_congr
      intro u hu; rw [uIcc_of_le hv.1] at hu
      exact hpart5 j u (hu.2.trans hv.2)
    refine ⟨hs, ?_⟩
    unfold payment
    rw [hpart5 j v hv.2, hs]
  -- Part 7: `sellerRev` equal via `sellerRev_apMech`!
  have hpart7 : ∀ j : Fin M.m,
      sellerRev M (duopolyAPProfile M hm p₁ p₂ j) θ' j =
        sellerRev M (duopolyAPProfile M hm p₁ p₂ j) θ j := by
    intro j
    have hrev_p : ∀ (p : APParam),
        effDist M θ' j p.r = effDist M θ j p.r →
        effDist M θ' j p.β = effDist M θ j p.β →
        (∀ u ∈ Icc p.β 1, effDist M θ' j u = effDist M θ j u) →
        sellerRev M (apMech p) θ' j = sellerRev M (apMech p) θ j := by
      intro p hpr hpβ htop_p
      rw [sellerRev_apMech, sellerRev_apMech]
      unfold apRevFormula
      rw [hpr, hpβ]
      dsimp only
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu; rw [uIcc_of_le p.hβ1] at hu; dsimp only; rw [htop_p u hu]
    rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
    · dsimp only [duopolyAPProfile]; simp only [ite_true]
      exact hrev_p p₁ (hpart1 0).1 (hpart1 0).2.1
        (fun u hu => hpart2 0 u ⟨(min_le_left _ _).trans hu.1, hu.2⟩)
    · dsimp only [duopolyAPProfile]
      simp only [ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
      exact hrev_p p₂ (hpart1 (rivalIdx M)).2.2.1 (hpart1 (rivalIdx M)).2.2.2
        (fun u hu => hpart2 (rivalIdx M) u ⟨(min_le_right _ _).trans hu.1, hu.2⟩)
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6, hpart7⟩

/-- At the top corner `min p₁.r p₂.r = 1` (`p₁ = p₂ = (1, 1)`), every continuation yields zero
revenue for both sellers. -/
theorem duopoly_ap_rev_one (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    (hmin1 : min p₁.r p₂.r = 1) (θ : VisitStrategy M) (j : Fin M.m) :
    sellerRev M (duopolyAPProfile M hm p₁ p₂ j) θ j = 0 := by
  have hp1r : p₁.r = 1 := le_antisymm p₁.hr1 (by linarith [min_le_left p₁.r p₂.r])
  have hp1β : p₁.β = 1 := le_antisymm p₁.hβ1 (by linarith [p₁.hrβ])
  have hp2r : p₂.r = 1 := le_antisymm p₂.hr1 (by linarith [min_le_right p₁.r p₂.r])
  have hp2β : p₂.β = 1 := le_antisymm p₂.hβ1 (by linarith [p₂.hrβ])
  have hzero : ∀ (p : APParam), p.r = 1 → p.β = 1 → sellerRev M (apMech p) θ j = 0 := by
    intro p hr hβ
    rw [sellerRev_apMech]
    unfold apRevFormula
    rw [hr, hβ, vs_effDist_one, intervalIntegral.integral_same]
    ring
  rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
  · dsimp only [duopolyAPProfile]; simp only [ite_true]; exact hzero p₁ hp1r hp1β
  · dsimp only [duopolyAPProfile]
    simp only [ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
    exact hzero p₂ hp2r hp2β

/-- Unique continuation revenue `apRev M hm p₁ p₂` of seller `0` in the duopoly asking-price game. -/
noncomputable def apRev (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) : ℝ :=
  sellerRev M (apMech p₁) (exists_duopoly_ap_isSR M hm p₁ p₂).choose 0

/-- For EVERY `IsSR` continuation `θ` of `(apMech p₁, apMech p₂)`, seller `0`'s revenue equals
`apRev M hm p₁ p₂`. -/
theorem apRev_eq_sellerRev (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    sellerRev M (apMech p₁) θ 0 = apRev M hm p₁ p₂ := by
  unfold apRev
  have hSR0 := (exists_duopoly_ap_isSR M hm p₁ p₂).choose_spec
  rcases lt_or_ge (min p₁.r p₂.r) 1 with hlt | hge
  · have h := (thm_duopoly_ap_unique M hm p₁ p₂ hSR0 hSR hlt).2.2.2.2.2.2 0
    simpa only [duopolyAPProfile, ite_true] using h
  · have hmin1 : min p₁.r p₂.r = 1 := le_antisymm ((min_le_left _ _).trans p₁.hr1) hge
    have h1 := duopoly_ap_rev_one M hm p₁ p₂ hmin1 θ 0
    have h2 := duopoly_ap_rev_one M hm p₁ p₂ hmin1 (exists_duopoly_ap_isSR M hm p₁ p₂).choose 0
    simpa only [duopolyAPProfile, ite_true] using h1.trans h2.symm

/-- Lipschitz bound on powers over `[0, 1]`: `|x^k - y^k| ≤ k * |x - y|`. -/
private lemma abs_pow_sub_pow_le_unit {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [hrew]
    calc |x * (x ^ k - y ^ k) + (x - y) * y ^ k|
        ≤ |x * (x ^ k - y ^ k)| + |(x - y) * y ^ k| := abs_add_le _ _
      _ = |x| * |x ^ k - y ^ k| + |x - y| * |y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |x - y|) + |x - y| * 1 := by
          have h1 : |x| * |x ^ k - y ^ k| ≤ 1 * ((k : ℝ) * |x - y|) :=
            mul_le_mul (by rwa [abs_of_nonneg hx0]) ih (abs_nonneg _) zero_le_one
          have h2 : |x - y| * |y ^ k| ≤ |x - y| * 1 :=
            mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (pow_nonneg hy0 k)]; exact pow_le_one₀ hy0 hy1) (abs_nonneg _)
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- Joint evaluation convergence: if `Gs k → G₀` in `C(UnitI, ℝ)` and `v k → v₀`, then
`extendUnitI (Gs k) (v k) → extendUnitI G₀ v₀`. -/
private lemma tendsto_extendUnitI_eval_joint {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    {vs : ℕ → ℝ} {v₀ : ℝ}
    (hG : Tendsto Gs atTop (𝓝 G₀)) (hv : Tendsto vs atTop (𝓝 v₀)) :
    Tendsto (fun k => extendUnitI (Gs k) (vs k)) atTop (𝓝 (extendUnitI G₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ k in atTop, dist (Gs k) G₀ < ε / 2 :=
    Metric.tendsto_nhds.mp hG (ε / 2) (by linarith)
  have h2 : ∀ᶠ k in atTop, dist (extendUnitI G₀ (vs k)) (extendUnitI G₀ v₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (((extendUnitI_continuous G₀).tendsto v₀).comp hv) (ε / 2) (by linarith)
  filter_upwards [h1, h2] with k hk1 hk2
  have htri := dist_triangle (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) (extendUnitI G₀ v₀)
  have hstep : dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) ≤ dist (Gs k) G₀ :=
    extendUnitI_dist_le (Gs k) G₀ (vs k)
  linarith

/-- Continuity of `apRevFormula` along sequences `(p k, Gs k) → (p₀, G₀)` in `APParam × EffDistSet M`. -/
private lemma tendsto_apRevFormula (M : Market) {ps : ℕ → APParam} {p₀ : APParam}
    {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    (hp : Tendsto ps atTop (𝓝 p₀))
    (hGs : ∀ k, Gs k ∈ EffDistSet M) (hG₀ : G₀ ∈ EffDistSet M)
    (hG : Tendsto Gs atTop (𝓝 G₀)) :
    Tendsto (fun k => apRevFormula M (ps k) (extendUnitI (Gs k))) atTop
      (𝓝 (apRevFormula M p₀ (extendUnitI G₀))) := by
  have hr : Tendsto (fun k => (ps k).r) atTop (𝓝 p₀.r) := (APParam.continuous_r.tendsto p₀).comp hp
  have hβ : Tendsto (fun k => (ps k).β) atTop (𝓝 p₀.β) := (APParam.continuous_β.tendsto p₀).comp hp
  have hGr : Tendsto (fun k => extendUnitI (Gs k) (ps k).r) atTop (𝓝 (extendUnitI G₀ p₀.r)) :=
    tendsto_extendUnitI_eval_joint hG hr
  have hGβ : Tendsto (fun k => extendUnitI (Gs k) (ps k).β) atTop (𝓝 (extendUnitI G₀ p₀.β)) :=
    tendsto_extendUnitI_eval_joint hG hβ
  have hxbar : Tendsto (fun k => poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β))
      atTop (𝓝 (poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β))) :=
    ((continuous_poolAvg M.n (by have := M.hn; omega)).tendsto _).comp (hGr.prodMk_nhds hGβ)
  have hInt : Tendsto (fun k => ∫ v in (ps k).β..1,
        ((M.n : ℝ) * (extendUnitI (Gs k) v) ^ (M.n - 1) -
          ((M.n : ℝ) - 1) * (extendUnitI (Gs k) v) ^ M.n)) atTop
      (𝓝 (∫ v in p₀.β..1,
        ((M.n : ℝ) * (extendUnitI G₀ v) ^ (M.n - 1) -
          ((M.n : ℝ) - 1) * (extendUnitI G₀ v) ^ M.n))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let hfun : C(UnitI, ℝ) → ℝ → ℝ := fun G v =>
      (M.n : ℝ) * (extendUnitI G v) ^ (M.n - 1) - ((M.n : ℝ) - 1) * (extendUnitI G v) ^ M.n
    have hh_cont : ∀ G, Continuous (hfun G) := fun G =>
      (continuous_const.mul ((extendUnitI_continuous G).pow _)).sub
        (continuous_const.mul ((extendUnitI_continuous G).pow _))
    have hCpos : (0 : ℝ) < 2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ) := by
      have := M.n_pos_real; positivity
    have h1 : ∀ᶠ k in atTop, dist (ps k).β p₀.β < ε / (2 * (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ))) :=
      Metric.tendsto_nhds.mp hβ _ (div_pos hε (by positivity))
    have h2 : ∀ᶠ k in atTop, dist (Gs k) G₀ < ε / (2 * (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ))) :=
      Metric.tendsto_nhds.mp hG _ (div_pos hε (by positivity))
    filter_upwards [h1, h2] with k hk1 hk2
    change |(∫ v in (ps k).β..1, hfun (Gs k) v) - (∫ v in p₀.β..1, hfun G₀ v)| < ε
    have hsplit : (∫ v in (ps k).β..1, hfun (Gs k) v) =
        (∫ v in (ps k).β..p₀.β, hfun (Gs k) v) + (∫ v in p₀.β..1, hfun (Gs k) v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hh_cont (Gs k)).intervalIntegrable _ _) ((hh_cont (Gs k)).intervalIntegrable _ _)).symm
    have hsub_int : (∫ v in p₀.β..1, hfun (Gs k) v) - (∫ v in p₀.β..1, hfun G₀ v) =
        ∫ v in p₀.β..1, (hfun (Gs k) v - hfun G₀ v) :=
      (intervalIntegral.integral_sub ((hh_cont (Gs k)).intervalIntegrable _ _)
        ((hh_cont G₀).intervalIntegrable _ _)).symm
    have hrew : (∫ v in (ps k).β..1, hfun (Gs k) v) - (∫ v in p₀.β..1, hfun G₀ v) =
        (∫ v in (ps k).β..p₀.β, hfun (Gs k) v) + (∫ v in p₀.β..1, (hfun (Gs k) v - hfun G₀ v)) := by
      rw [hsplit, ← hsub_int]; ring
    rw [hrew]
    have hbd1 : |∫ v in (ps k).β..p₀.β, hfun (Gs k) v| ≤ (2 * (M.n : ℝ)) * |(ps k).β - p₀.β| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (M.n : ℝ))
        (a := (ps k).β) (b := p₀.β) (f := hfun (Gs k)) (fun v hv => by
          rw [Real.norm_eq_abs]
          have hv01 : v ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_eq_union] at hv
            rcases hv with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨(ps k).hβ0.trans h1'.le, h2'.trans p₀.hβ1⟩
            · exact ⟨p₀.hβ0.trans h1'.le, h2'.trans (ps k).hβ1⟩
          have hm := extendUnitI_mem_Icc (hGs k) hv01
          have h0 : 0 ≤ extendUnitI (Gs k) v := (M.F_mem_Icc_Iic hv01.2).1.trans hm.1
          have hp1 : (extendUnitI (Gs k) v) ^ (M.n - 1) ≤ 1 := pow_le_one₀ h0 hm.2
          have hp2 : (extendUnitI (Gs k) v) ^ M.n ≤ 1 := pow_le_one₀ h0 hm.2
          have hp1nn : 0 ≤ (extendUnitI (Gs k) v) ^ (M.n - 1) := pow_nonneg h0 _
          have hp2nn : 0 ≤ (extendUnitI (Gs k) v) ^ M.n := pow_nonneg h0 _
          have hn1nn : (0 : ℝ) ≤ (M.n : ℝ) - 1 := M.n_sub_one_pos_real.le
          dsimp only [hfun]
          rw [abs_le]; constructor <;> nlinarith [M.n_pos_real])
      simpa only [Real.norm_eq_abs, abs_sub_comm p₀.β (ps k).β] using hbd
    have hbd2 : |∫ v in p₀.β..1, (hfun (Gs k) v - hfun G₀ v)| ≤
        (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀) (a := p₀.β) (b := 1)
        (f := fun v => hfun (Gs k) v - hfun G₀ v) (fun v hv => by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le p₀.hβ1] at hv
          have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨p₀.hβ0.trans hv.1.le, hv.2⟩
          have hm1 := extendUnitI_mem_Icc (hGs k) hv01
          have hm0 := extendUnitI_mem_Icc hG₀ hv01
          have hx0 : 0 ≤ extendUnitI (Gs k) v := (M.F_mem_Icc_Iic hv01.2).1.trans hm1.1
          have hy0 : 0 ≤ extendUnitI G₀ v := (M.F_mem_Icc_Iic hv01.2).1.trans hm0.1
          have hdist_v : |extendUnitI (Gs k) v - extendUnitI G₀ v| ≤ dist (Gs k) G₀ := by
            simpa only [Real.dist_eq] using extendUnitI_dist_le (Gs k) G₀ v
          have hp1 := abs_pow_sub_pow_le_unit hx0 hm1.2 hy0 hm0.2 (M.n - 1)
          have hp2 := abs_pow_sub_pow_le_unit hx0 hm1.2 hy0 hm0.2 M.n
          have hsub_eq : hfun (Gs k) v - hfun G₀ v =
              (M.n : ℝ) * ((extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1)) -
              ((M.n : ℝ) - 1) * ((extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n) := by
            dsimp only [hfun]; ring
          rw [hsub_eq]
          have hcast : ((M.n - 1 : ℕ) : ℝ) ≤ (M.n : ℝ) := by
            have := M.hn; exact_mod_cast Nat.sub_le M.n 1
          calc |(M.n : ℝ) * ((extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1)) -
                  ((M.n : ℝ) - 1) * ((extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n)|
              ≤ |(M.n : ℝ) * ((extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1))| +
                |((M.n : ℝ) - 1) * ((extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n)| :=
                abs_sub _ _
            _ = (M.n : ℝ) * |(extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1)| +
                ((M.n : ℝ) - 1) * |(extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n| := by
                rw [abs_mul, abs_mul, abs_of_nonneg M.n_pos_real.le, abs_of_nonneg M.n_sub_one_pos_real.le]
            _ ≤ (M.n : ℝ) * ((M.n : ℝ) * dist (Gs k) G₀) + (M.n : ℝ) * ((M.n : ℝ) * dist (Gs k) G₀) := by
                have ha : |(extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1)| ≤
                    (M.n : ℝ) * dist (Gs k) G₀ :=
                  hp1.trans (mul_le_mul hcast hdist_v (abs_nonneg _) M.n_pos_real.le)
                have hb : |(extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n| ≤
                    (M.n : ℝ) * dist (Gs k) G₀ :=
                  hp2.trans (mul_le_mul_of_nonneg_left hdist_v M.n_pos_real.le)
                have h1' : (M.n : ℝ) * |(extendUnitI (Gs k) v) ^ (M.n - 1) - (extendUnitI G₀ v) ^ (M.n - 1)| ≤
                    (M.n : ℝ) * ((M.n : ℝ) * dist (Gs k) G₀) := mul_le_mul_of_nonneg_left ha M.n_pos_real.le
                have h2' : ((M.n : ℝ) - 1) * |(extendUnitI (Gs k) v) ^ M.n - (extendUnitI G₀ v) ^ M.n| ≤
                    (M.n : ℝ) * ((M.n : ℝ) * dist (Gs k) G₀) :=
                  mul_le_mul (by linarith) hb (abs_nonneg _) M.n_pos_real.le
                linarith
            _ = (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ := by ring)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p₀.hβ1)] at hbd
      have h1b : 1 - p₀.β ≤ 1 := by linarith [p₀.hβ0]
      have hnn : 0 ≤ (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ := by positivity
      calc |∫ v in p₀.β..1, (hfun (Gs k) v - hfun G₀ v)|
          ≤ (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ * (1 - p₀.β) := hbd
        _ ≤ (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ * 1 := mul_le_mul_of_nonneg_left h1b hnn
        _ = (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ := mul_one _
    have htri := abs_add_le (∫ v in (ps k).β..p₀.β, hfun (Gs k) v)
      (∫ v in p₀.β..1, (hfun (Gs k) v - hfun G₀ v))
    rw [Real.dist_eq] at hk1
    have ht1 : (2 * (M.n : ℝ)) * |(ps k).β - p₀.β| < ε / 2 := by
      have hle : (2 * (M.n : ℝ)) * |(ps k).β - p₀.β| ≤
          (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) * |(ps k).β - p₀.β| :=
        mul_le_mul_of_nonneg_right (by nlinarith [M.n_pos_real]) (abs_nonneg _)
      have hmul := mul_lt_mul_of_pos_left hk1 hCpos
      have hsimp : (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) *
          (ε / (2 * (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)))) = ε / 2 := by
        have hne : (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) ≠ 0 := hCpos.ne'
        rw [mul_div_assoc', mul_comm _ ε, mul_div_mul_right _ _ hne]
      linarith
    have ht2 : (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ < ε / 2 := by
      have hle : (2 * (M.n : ℝ) ^ 2) * dist (Gs k) G₀ ≤
          (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) * dist (Gs k) G₀ :=
        mul_le_mul_of_nonneg_right (by linarith [M.n_pos_real]) dist_nonneg
      have hmul := mul_lt_mul_of_pos_left hk2 hCpos
      have hsimp : (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) *
          (ε / (2 * (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)))) = ε / 2 := by
        have hne : (2 * (M.n : ℝ) ^ 2 + 2 * (M.n : ℝ)) ≠ 0 := hCpos.ne'
        rw [mul_div_assoc', mul_comm _ ε, mul_div_mul_right _ _ hne]
      linarith
    linarith
  dsimp only [apRevFormula]
  have ht1 := (((tendsto_const_nhds (x := (M.n : ℝ))).mul hr).mul hxbar).mul (hGβ.sub hGr)
  have ht2 := (((tendsto_const_nhds (x := (M.n : ℝ))).mul (hβ.sub hr)).mul hxbar).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hGβ)
  exact (((ht1.sub ht2).add (tendsto_const_nhds (x := (1 : ℝ)))).sub (hβ.mul (hGβ.pow M.n))).sub hInt

/-- Unified formula for `surplus M (apMech p) G v` on `[0, 1]` with no case splits. -/
private lemma surplus_apMech_unified (M : Market) (p : APParam) {G : ℝ → ℝ}
    (hmono : MonotoneOn G (Iic 1)) (hnn : ∀ v ≤ 1, 0 ≤ G v) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    surplus M (apMech p) G v =
      max 0 (min v p.β - p.r) * poolAvg M.n (G p.r) (G p.β) +
        ∫ t in (min v p.β)..v, (G t) ^ (M.n - 1) := by
  rcases le_or_gt v p.r with hvr | hrv
  · rw [surplus_zero_of_le_r M (apMech p) G hv.1 (by rw [apMech_r]; exact hvr)]
    have hmin : min v p.β = v := min_eq_left (hvr.trans p.hrβ)
    rw [hmin, max_eq_left (by linarith), zero_mul, intervalIntegral.integral_same, add_zero]
  · rcases le_or_gt v p.β with hvβ | hβv
    · rw [surplus_apMech_in_pool M p G hmono hnn hrv.le hvβ, min_eq_left hvβ,
          max_eq_right (by linarith), intervalIntegral.integral_same, add_zero]
    · rw [surplus_apMech_ge_β M p G hmono hnn hβv.le hv.2, min_eq_right hβv.le,
          max_eq_right (sub_nonneg.mpr p.hrβ)]

/-- Uniform convergence of `surplus M (apMech (ps k)) (extendUnitI (Gs k))` on `[0, 1]`. -/
private lemma tendsto_surplus_apMech_unif (M : Market) {ps : ℕ → APParam} {p₀ : APParam}
    {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    (hp : Tendsto ps atTop (𝓝 p₀))
    (hGs : ∀ k, Gs k ∈ EffDistSet M) (hG₀ : G₀ ∈ EffDistSet M)
    (hG : Tendsto Gs atTop (𝓝 G₀)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |surplus M (apMech (ps k)) (extendUnitI (Gs k)) v -
        surplus M (apMech p₀) (extendUnitI G₀) v| < ε := by
  have hmono : ∀ {G : C(UnitI, ℝ)}, G ∈ EffDistSet M → MonotoneOn (extendUnitI G) (Iic 1) := by
    intro G hG' u hu v hv huv
    have hclamp0 : ∀ x ≤ (0 : ℝ), extendUnitI G x = G ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := fun x hx => by
      unfold extendUnitI; congr 1; ext; dsimp only
      rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx]
    rcases le_total u 0 with hu0 | hu0
    · rcases le_total v 0 with hv0 | hv0
      · rw [hclamp0 u hu0, hclamp0 v hv0]
      · rw [hclamp0 u hu0, extendUnitI_eq ⟨hv0, hv⟩]
        have h := hG'.2 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ⟨v, ⟨hv0, hv⟩⟩ hv0
        linarith [h.1]
    · rw [extendUnitI_eq ⟨hu0, hu⟩, extendUnitI_eq ⟨hu0.trans huv, hv⟩]
      have h := hG'.2 ⟨u, ⟨hu0, hu⟩⟩ ⟨v, ⟨hu0.trans huv, hv⟩⟩ huv
      linarith [h.1]
  have hnn : ∀ {G : C(UnitI, ℝ)}, G ∈ EffDistSet M → ∀ v ≤ 1, 0 ≤ extendUnitI G v := by
    intro G hG' v hv
    rcases le_total v 0 with hv0 | hv0
    · have h0 : extendUnitI G v = extendUnitI G 0 := by
        unfold extendUnitI; congr 1; ext; dsimp only
        rw [min_eq_left (hv0.trans zero_le_one), max_eq_left hv0, min_eq_left zero_le_one, max_self]
      rw [h0]; exact (M.F_mem_Icc_Iic zero_le_one).1.trans (extendUnitI_mem_Icc hG' ⟨le_rfl, zero_le_one⟩).1
    · exact (M.F_mem_Icc_Iic hv).1.trans (extendUnitI_mem_Icc hG' ⟨hv0, hv⟩).1
  have hr : Tendsto (fun k => (ps k).r) atTop (𝓝 p₀.r) := (APParam.continuous_r.tendsto p₀).comp hp
  have hβ : Tendsto (fun k => (ps k).β) atTop (𝓝 p₀.β) := (APParam.continuous_β.tendsto p₀).comp hp
  have hGr := tendsto_extendUnitI_eval_joint hG hr
  have hGβ := tendsto_extendUnitI_eval_joint hG hβ
  have hxbar : Tendsto (fun k => poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β))
      atTop (𝓝 (poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β))) :=
    ((continuous_poolAvg M.n (by have := M.hn; omega)).tendsto _).comp (hGr.prodMk_nhds hGβ)
  intro ε hε
  have hN1 : ∀ᶠ k in atTop, dist (ps k).r p₀.r < ε / 5 := Metric.tendsto_nhds.mp hr _ (by linarith)
  have hN2 : ∀ᶠ k in atTop, dist (ps k).β p₀.β < ε / 5 := Metric.tendsto_nhds.mp hβ _ (by linarith)
  have hN3 : ∀ᶠ k in atTop, dist (poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β))
      (poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β)) < ε / 5 :=
    Metric.tendsto_nhds.mp hxbar _ (by linarith)
  have hN4 : ∀ᶠ k in atTop, dist (Gs k) G₀ < ε / (5 * (M.n : ℝ)) :=
    Metric.tendsto_nhds.mp hG _ (div_pos hε (by have := M.n_pos_real; positivity))
  have hall := (hN1.and hN2).and (hN3.and hN4)
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun k hk v hv => ?_⟩
  obtain ⟨⟨hkr, hkβ⟩, ⟨hkx, hkG⟩⟩ := hN k hk
  rw [Real.dist_eq] at hkr hkβ hkx
  rw [surplus_apMech_unified M (ps k) (hmono (hGs k)) (hnn (hGs k)) hv,
      surplus_apMech_unified M p₀ (hmono hG₀) (hnn hG₀) hv]
  set A1 := max 0 (min v (ps k).β - (ps k).r)
  set A0 := max 0 (min v p₀.β - p₀.r)
  set X1 := poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β)
  set X0 := poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β)
  have hA1_le : |A1| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [min_le_left v (ps k).β, (ps k).hr0, hv.2])
  have hX0_le : |X0| ≤ 1 := by
    have hr0 := extendUnitI_mem_Icc hG₀ ⟨p₀.hr0, p₀.hr1⟩
    have hβ0 := extendUnitI_mem_Icc hG₀ ⟨p₀.hβ0, p₀.hβ1⟩
    have hnn0 := poolAvg_nonneg M.hn ((M.F_mem_Icc_Iic p₀.hr1).1.trans hr0.1)
      ((M.F_mem_Icc_Iic p₀.hβ1).1.trans hβ0.1)
    have hle0 := poolAvg_le_one M.hn ((M.F_mem_Icc_Iic p₀.hr1).1.trans hr0.1) hr0.2
      ((M.F_mem_Icc_Iic p₀.hβ1).1.trans hβ0.1) hβ0.2
    rw [abs_of_nonneg hnn0]; exact hle0
  have hmin_diff : |min v (ps k).β - min v p₀.β| ≤ |(ps k).β - p₀.β| := by
    rw [abs_le]
    rcases le_total v (ps k).β with h1 | h1 <;> rcases le_total v p₀.β with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self ((ps k).β - p₀.β), neg_le_abs ((ps k).β - p₀.β)]
  have hA_diff : |A1 - A0| ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| := by
    have hmax_diff : |A1 - A0| ≤ |(min v (ps k).β - (ps k).r) - (min v p₀.β - p₀.r)| := by
      set x := min v (ps k).β - (ps k).r
      set y := min v p₀.β - p₀.r
      change |max 0 x - max 0 y| ≤ |x - y|
      rw [abs_le]
      rcases le_total (0 : ℝ) x with h1 | h1 <;> rcases le_total (0 : ℝ) y with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, h1, h2] <;>
        constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    calc |A1 - A0| ≤ |(min v (ps k).β - min v p₀.β) - ((ps k).r - p₀.r)| := by
          simpa [sub_sub_sub_comm] using hmax_diff
      _ ≤ |min v (ps k).β - min v p₀.β| + |(ps k).r - p₀.r| := abs_sub _ _
      _ ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| := by linarith
  have hterm1 : |A1 * X1 - A0 * X0| ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| + |X1 - X0| := by
    have hrew : A1 * X1 - A0 * X0 = A1 * (X1 - X0) + (A1 - A0) * X0 := by ring
    rw [hrew]
    calc |A1 * (X1 - X0) + (A1 - A0) * X0|
        ≤ |A1 * (X1 - X0)| + |(A1 - A0) * X0| := abs_add_le _ _
      _ = |A1| * |X1 - X0| + |A1 - A0| * |X0| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |X1 - X0| + |A1 - A0| * 1 := by
          linarith [mul_le_mul_of_nonneg_right hA1_le (abs_nonneg (X1 - X0)),
                    mul_le_mul_of_nonneg_left hX0_le (abs_nonneg (A1 - A0))]
      _ ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| + |X1 - X0| := by linarith
  have hterm2 : |(∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
      (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))| ≤
      |(ps k).β - p₀.β| + (M.n : ℝ) * dist (Gs k) G₀ := by
    have hc1 : Continuous (fun t => (extendUnitI (Gs k) t) ^ (M.n - 1)) :=
      (extendUnitI_continuous (Gs k)).pow _
    have hc0 : Continuous (fun t => (extendUnitI G₀ t) ^ (M.n - 1)) :=
      (extendUnitI_continuous G₀).pow _
    have hsplit : (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) =
        (∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)) +
        (∫ t in (min v p₀.β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)).symm
    have hsub_i : (∫ t in (min v p₀.β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)) =
        ∫ t in (min v p₀.β)..v, ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1)) :=
      (intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)).symm
    have hrew : (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)) =
        (∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)) +
        (∫ t in (min v p₀.β)..v, ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))) := by
      rw [hsplit, ← hsub_i]; ring
    rw [hrew]
    have h1 : |∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)| ≤
        |(ps k).β - p₀.β| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := min v (ps k).β) (b := min v p₀.β) (f := fun t => (extendUnitI (Gs k) t) ^ (M.n - 1))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          have ht01 : t ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_eq_union] at ht
            rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨(le_min hv.1 (ps k).hβ0).trans h1'.le, h2'.trans ((min_le_left _ _).trans hv.2)⟩
            · exact ⟨(le_min hv.1 p₀.hβ0).trans h1'.le, h2'.trans ((min_le_left _ _).trans hv.2)⟩
          have hm := extendUnitI_mem_Icc (hGs k) ht01
          have h0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm.1
          rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 hm.2)
      rw [Real.norm_eq_abs, one_mul, abs_sub_comm] at hbd
      exact hbd.trans hmin_diff
    have h2 : |∫ t in (min v p₀.β)..v,
        ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))| ≤
        (M.n : ℝ) * dist (Gs k) G₀ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (M.n : ℝ) * dist (Gs k) G₀) (a := min v p₀.β) (b := v)
        (f := fun t => (extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le (min_le_left v p₀.β)] at ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(le_min hv.1 p₀.hβ0).trans ht.1.le, ht.2.trans hv.2⟩
          have hm1 := extendUnitI_mem_Icc (hGs k) ht01
          have hm0 := extendUnitI_mem_Icc hG₀ ht01
          have hx0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm1.1
          have hy0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm0.1
          have hp := abs_pow_sub_pow_le_unit hx0 hm1.2 hy0 hm0.2 (M.n - 1)
          have hcast : ((M.n - 1 : ℕ) : ℝ) ≤ (M.n : ℝ) := by
            have := M.hn; exact_mod_cast Nat.sub_le M.n 1
          have hd : |extendUnitI (Gs k) t - extendUnitI G₀ t| ≤ dist (Gs k) G₀ := by
            simpa only [Real.dist_eq] using extendUnitI_dist_le (Gs k) G₀ t
          exact hp.trans (mul_le_mul hcast hd (abs_nonneg _) M.n_pos_real.le))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left v p₀.β))] at hbd
      have hlen : v - min v p₀.β ≤ 1 := by linarith [hv.2, le_min hv.1 p₀.hβ0]
      calc |∫ t in (min v p₀.β)..v, ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))|
          ≤ (M.n : ℝ) * dist (Gs k) G₀ * (v - min v p₀.β) := hbd
        _ ≤ (M.n : ℝ) * dist (Gs k) G₀ * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (M.n : ℝ) * dist (Gs k) G₀ := mul_one _
    exact (abs_add_le _ _).trans (by linarith)
  have hcomb : |A1 * X1 + (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
      (A0 * X0 + (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)))| ≤
      |A1 * X1 - A0 * X0| +
        |(∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
         (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))| := by
    have hrew : A1 * X1 + (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (A0 * X0 + (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))) =
        (A1 * X1 - A0 * X0) + ((∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
          (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))) := by ring
    rw [hrew]; exact abs_add_le _ _
  have hGmul : (M.n : ℝ) * dist (Gs k) G₀ < ε / 5 := by
    have := mul_lt_mul_of_pos_left hkG M.n_pos_real
    have hsimp : (M.n : ℝ) * (ε / (5 * (M.n : ℝ))) = ε / 5 := by field_simp [M.n_pos_real.ne']
    linarith
  linarith

/-- Closed-graph property of SR effective distributions: if `(p₁^k, p₂^k) → (p₁, p₂)`, `θ^k` is SR
for `(p₁^k, p₂^k)`, and `effDistToC M (θ^k) 0 → G₀ ∈ EffDistSet M`, then any strategy `θ^*`
realizing `G₀` is SR for `(p₁, p₂)`. -/
private lemma isSR_of_effDist_limit (M : Market) (hm : M.m = 2)
    {p₁s p₂s : ℕ → APParam} {p₁ p₂ : APParam}
    {θs : ℕ → VisitStrategy M} {G₀ : C(UnitI, ℝ)} {θstar : VisitStrategy M}
    (hp1 : Tendsto p₁s atTop (𝓝 p₁)) (hp2 : Tendsto p₂s atTop (𝓝 p₂))
    (hSRs : ∀ k, IsSR M (duopolyAPProfile M hm (p₁s k) (p₂s k)) (θs k))
    (hG₀ : G₀ ∈ EffDistSet M)
    (hG_lim : Tendsto (fun k => effDistToC M (θs k) 0) atTop (𝓝 G₀))
    (hθstar : ∀ v ∈ Icc (0 : ℝ) 1, effDist M θstar 0 v = extendUnitI G₀ v) :
    IsSR M (duopolyAPProfile M hm p₁ p₂) θstar := by
  have hGstar0 : effDistToC M θstar 0 = G₀ := by
    ext ⟨v, hv⟩
    change effDist M θstar 0 v = G₀ ⟨v, hv⟩
    rw [hθstar v hv, extendUnitI_eq hv]
  have hGstar_rival_lim : Tendsto (fun k => effDistToC M (θs k) (rivalIdx M)) atTop
      (𝓝 (effDistToC M θstar (rivalIdx M))) := by
    rw [Metric.tendsto_nhds] at hG_lim ⊢
    intro ε hε
    filter_upwards [hG_lim ε hε] with k hk
    have hdist_eq : dist (effDistToC M (θs k) (rivalIdx M)) (effDistToC M θstar (rivalIdx M)) =
        dist (effDistToC M (θs k) 0) G₀ := by
      rw [← hGstar0, ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup]
      congr 1; ext ⟨v, hv⟩
      change |effDist M (θs k) (rivalIdx M) v - effDist M θstar (rivalIdx M) v| =
        |effDist M (θs k) 0 v - effDist M θstar 0 v|
      have s1 := duopoly_effDist_sum M hm (θs k) hv.2
      have s2 := duopoly_effDist_sum M hm θstar hv.2
      have hrew : effDist M (θs k) (rivalIdx M) v - effDist M θstar (rivalIdx M) v =
          -(effDist M (θs k) 0 v - effDist M θstar 0 v) := by linarith
      rw [hrew, abs_neg]
    rwa [hdist_eq]
  -- Uniform convergence of `σ_k → σ^*` on `[0, 1]`!
  have hσ_unif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |apSigma M (p₁s k) (p₂s k) (θs k) v - apSigma M p₁ p₂ θstar v| < ε := by
    intro ε hε
    have hu1 := tendsto_surplus_apMech_unif M hp1 (fun k => effDistToC_mem M (θs k) 0) hG₀ hG_lim
      (ε / 2) (by linarith)
    have hu2 := tendsto_surplus_apMech_unif M hp2 (fun k => effDistToC_mem M (θs k) (rivalIdx M))
      (effDistToC_mem M θstar (rivalIdx M)) hGstar_rival_lim (ε / 2) (by linarith)
    obtain ⟨N1, hN1⟩ := hu1
    obtain ⟨N2, hN2⟩ := hu2
    refine ⟨max N1 N2, fun k hk v hv => ?_⟩
    have hs_eq : ∀ (p : APParam) (θ : VisitStrategy M) (j : Fin M.m),
        surplus M (apMech p) (effDist M θ j) v =
          surplus M (apMech p) (extendUnitI (effDistToC M θ j)) v := by
      intro p θ j; unfold surplus
      apply intervalIntegral.integral_congr
      intro u hu; rw [uIcc_of_le hv.1] at hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hv.2⟩
      have heq_f : ∀ w ∈ Icc (0 : ℝ) 1, extendUnitI (effDistToC M θ j) w = effDist M θ j w := by
        intro w hw; rw [extendUnitI_eq hw]; rfl
      rcases lt_trichotomy u p.r with hlt | rfl | hgt
      · rw [alloc_apMech_lt_r M p _ hlt, alloc_apMech_lt_r M p _ hlt]
      · rw [alloc_apMech_at_r, alloc_apMech_at_r, heq_f p.r ⟨p.hr0, p.hr1⟩]
      · rcases lt_or_ge u p.β with hltβ | hgeβ
        · rw [alloc_apMech_in_pool M p _ hgt hltβ, alloc_apMech_in_pool M p _ hgt hltβ,
              heq_f p.r ⟨p.hr0, p.hr1⟩, heq_f p.β ⟨p.hβ0, p.hβ1⟩]
        · rw [alloc_apMech_ge_β M p _ hgeβ, alloc_apMech_ge_β M p _ hgeβ, heq_f u hu01]
    have h1 := hN1 k (le_trans (le_max_left _ _) hk) v hv
    have h2 := hN2 k (le_trans (le_max_right _ _) hk) v hv
    rw [← hs_eq (p₁s k) (θs k) 0, ← hGstar0, ← hs_eq p₁ θstar 0] at h1
    rw [← hs_eq (p₂s k) (θs k) (rivalIdx M), ← hs_eq p₂ θstar (rivalIdx M)] at h2
    unfold apSigma
    have hrew : (surplus M (apMech (p₁s k)) (effDist M (θs k) 0) v -
          surplus M (apMech (p₂s k)) (effDist M (θs k) (rivalIdx M)) v) -
        (surplus M (apMech p₁) (effDist M θstar 0) v -
          surplus M (apMech p₂) (effDist M θstar (rivalIdx M)) v) =
        (surplus M (apMech (p₁s k)) (effDist M (θs k) 0) v -
          surplus M (apMech p₁) (effDist M θstar 0) v) -
        (surplus M (apMech (p₂s k)) (effDist M (θs k) (rivalIdx M)) v -
          surplus M (apMech p₂) (effDist M θstar (rivalIdx M)) v) := by ring
    rw [hrew]; exact (abs_sub _ _).trans_lt (by linarith)
  -- Rational interval covering for `σ^* < 0 ⇒ θ^*.θ 0 = 0` a.e. and `σ^* > 0 ⇒ θ^*.θ 1 = 0` a.e.!
  let GoodNeg : ℚ × ℚ → Prop := fun ab =>
    M.a < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < 1 ∧
      ∀ v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ), apSigma M p₁ p₂ θstar v < 0
  let GoodPos : ℚ × ℚ → Prop := fun ab =>
    M.a < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < 1 ∧
      ∀ v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ), 0 < apSigma M p₁ p₂ θstar v
  have hae_neg_ab : ∀ ab : ℚ × ℚ, GoodNeg ab →
      ∀ᵐ v ∂volume, v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ 0 v = 0 := by
    intro ab hab
    obtain ⟨ha_gt, hab_lt, hb_lt, hneg⟩ := hab
    have hcont : ContinuousOn (apSigma M p₁ p₂ θstar) (Icc (ab.1 : ℝ) (ab.2 : ℝ)) :=
      (apSigma_continuousOn M p₁ p₂ θstar).mono (fun _ hv => hv.2.trans hb_lt.le)
    obtain ⟨vm, hvm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(ab.1 : ℝ), left_mem_Icc.mpr hab_lt.le⟩ hcont
    set δ := -apSigma M p₁ p₂ θstar vm
    have hδ : 0 < δ := by dsimp [δ]; linarith [hneg vm hvm]
    obtain ⟨N, hN⟩ := hσ_unif (δ / 2) (by linarith)
    have hconst_k : ∀ k ≥ N, effDist M (θs k) 0 (ab.2 : ℝ) = effDist M (θs k) 0 (ab.1 : ℝ) := by
      intro k hk
      apply duopoly_ap_effDist_const_of_sigma_neg M hm (p₁s k) (p₂s k) (hSRs k) hab_lt.le hb_lt.le
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans (ha_gt.le.trans ht.1.le), ht.2.le.trans hb_lt.le⟩
      have h1 := hN k hk t ht01
      have h2 : apSigma M p₁ p₂ θstar t ≤ apSigma M p₁ p₂ θstar vm := hmax ⟨ht.1.le, ht.2.le⟩
      have hlt_abs := (abs_lt.mp h1).2
      dsimp [δ] at hlt_abs; linarith
    have heval : ∀ (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k => effDist M (θs k) 0 v) atTop (𝓝 (effDist M θstar 0 v)) := by
      intro v hv
      have h := tendsto_extendUnitI_eval_joint hG_lim (tendsto_const_nhds (x := v))
      rw [← hθstar v hv] at h
      exact h.congr fun k => by rw [extendUnitI_eq hv]; rfl
    have ha01 : (ab.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans ha_gt.le, (hab_lt.trans hb_lt).le⟩
    have hb01 : (ab.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans (ha_gt.trans hab_lt).le, hb_lt.le⟩
    have heq_star : effDist M θstar 0 (ab.2 : ℝ) = effDist M θstar 0 (ab.1 : ℝ) :=
      tendsto_nhds_unique (heval _ hb01)
        ((heval _ ha01).congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk => (hconst_k k hk).symm⟩))
    have hint0 : ∫ v in Icc (ab.1 : ℝ) (ab.2 : ℝ), θstar.θ 0 v * M.f v = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_lt.le,
          ← effDist_sub θstar 0 (hab_lt.trans hb_lt).le hb_lt.le, heq_star, sub_self]
    have hnn_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))), 0 ≤ θstar.θ 0 v * M.f v := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun v hv =>
        mul_nonneg (θstar.hnonneg 0 v) (M.f_nonneg_Iic (hv.2.trans hb_lt.le))
    have hint_on : IntegrableOn (fun v => θstar.θ 0 v * M.f v) (Icc (ab.1 : ℝ) (ab.2 : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mp
        (θstar.mul_f_intervalIntegrable 0 (hab_lt.trans hb_lt).le hb_lt.le)
    have hzero_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))), θstar.θ 0 v * M.f v = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_on).mp hint0
    rw [ae_restrict_iff' measurableSet_Icc] at hzero_ae
    filter_upwards [hzero_ae] with v hv hvmem
    have hfpos : 0 < M.f v := M.hf_pos v ⟨ha_gt.le.trans hvmem.1, hvmem.2.trans hb_lt.le⟩
    exact (mul_eq_zero.mp (hv hvmem)).resolve_right hfpos.ne'
  have hae_pos_ab : ∀ ab : ℚ × ℚ, GoodPos ab →
      ∀ᵐ v ∂volume, v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ (rivalIdx M) v = 0 := by
    intro ab hab
    obtain ⟨ha_gt, hab_lt, hb_lt, hpos⟩ := hab
    have hcont : ContinuousOn (apSigma M p₁ p₂ θstar) (Icc (ab.1 : ℝ) (ab.2 : ℝ)) :=
      (apSigma_continuousOn M p₁ p₂ θstar).mono (fun _ hv => hv.2.trans hb_lt.le)
    obtain ⟨vm, hvm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(ab.1 : ℝ), left_mem_Icc.mpr hab_lt.le⟩ hcont
    set δ := apSigma M p₁ p₂ θstar vm
    have hδ : 0 < δ := hpos vm hvm
    obtain ⟨N, hN⟩ := hσ_unif (δ / 2) (by linarith)
    have hconst_k : ∀ k ≥ N,
        effDist M (θs k) (rivalIdx M) (ab.2 : ℝ) = effDist M (θs k) (rivalIdx M) (ab.1 : ℝ) := by
      intro k hk
      have hfull := duopoly_ap_effDist_full_of_sigma_pos M hm (p₁s k) (p₂s k) (hSRs k) hab_lt.le hb_lt.le
        (fun t ht => by
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans (ha_gt.le.trans ht.1.le), ht.2.le.trans hb_lt.le⟩
          have h1 := hN k hk t ht01
          have h2 : apSigma M p₁ p₂ θstar vm ≤ apSigma M p₁ p₂ θstar t := hmin ⟨ht.1.le, ht.2.le⟩
          have hlt_abs := (abs_lt.mp h1).1
          dsimp [δ] at hlt_abs; linarith)
      have s1 := duopoly_effDist_sum M hm (θs k) (hab_lt.trans hb_lt).le
      have s2 := duopoly_effDist_sum M hm (θs k) hb_lt.le
      linarith
    have heval : ∀ (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k => effDist M (θs k) (rivalIdx M) v) atTop (𝓝 (effDist M θstar (rivalIdx M) v)) := by
      intro v hv
      have h := tendsto_extendUnitI_eval_joint hGstar_rival_lim (tendsto_const_nhds (x := v))
      have h0 : extendUnitI (effDistToC M θstar (rivalIdx M)) v = effDist M θstar (rivalIdx M) v := by
        rw [extendUnitI_eq hv]; rfl
      rw [h0] at h
      exact h.congr fun k => by rw [extendUnitI_eq hv]; rfl
    have ha01 : (ab.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans ha_gt.le, (hab_lt.trans hb_lt).le⟩
    have hb01 : (ab.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans (ha_gt.trans hab_lt).le, hb_lt.le⟩
    have heq_star : effDist M θstar (rivalIdx M) (ab.2 : ℝ) = effDist M θstar (rivalIdx M) (ab.1 : ℝ) :=
      tendsto_nhds_unique (heval _ hb01)
        ((heval _ ha01).congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk => (hconst_k k hk).symm⟩))
    have hint0 : ∫ v in Icc (ab.1 : ℝ) (ab.2 : ℝ), θstar.θ (rivalIdx M) v * M.f v = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_lt.le,
          ← effDist_sub θstar (rivalIdx M) (hab_lt.trans hb_lt).le hb_lt.le, heq_star, sub_self]
    have hnn_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))),
        0 ≤ θstar.θ (rivalIdx M) v * M.f v := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun v hv =>
        mul_nonneg (θstar.hnonneg (rivalIdx M) v) (M.f_nonneg_Iic (hv.2.trans hb_lt.le))
    have hint_on : IntegrableOn (fun v => θstar.θ (rivalIdx M) v * M.f v)
        (Icc (ab.1 : ℝ) (ab.2 : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mp
        (θstar.mul_f_intervalIntegrable (rivalIdx M) (hab_lt.trans hb_lt).le hb_lt.le)
    have hzero_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))),
        θstar.θ (rivalIdx M) v * M.f v = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_on).mp hint0
    rw [ae_restrict_iff' measurableSet_Icc] at hzero_ae
    filter_upwards [hzero_ae] with v hv hvmem
    have hfpos : 0 < M.f v := M.hf_pos v ⟨ha_gt.le.trans hvmem.1, hvmem.2.trans hb_lt.le⟩
    exact (mul_eq_zero.mp (hv hvmem)).resolve_right hfpos.ne'
  -- Intersect over countable `ℚ × ℚ` and exclude endpoints `{M.a, 1}`
  have hall_neg : ∀ᵐ v ∂volume, ∀ ab : ℚ × ℚ, GoodNeg ab →
      v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ 0 v = 0 :=
    ae_all_iff.mpr fun ab => by
      by_cases h : GoodNeg ab
      · filter_upwards [hae_neg_ab ab h] with v hv _ hvmem; exact hv hvmem
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hall_pos : ∀ᵐ v ∂volume, ∀ ab : ℚ × ℚ, GoodPos ab →
      v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ (rivalIdx M) v = 0 :=
    ae_all_iff.mpr fun ab => by
      by_cases h : GoodPos ab
      · filter_upwards [hae_pos_ab ab h] with v hv _ hvmem; exact hv hvmem
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hne_a : ∀ᵐ v : ℝ ∂volume, v ≠ M.a := ae_iff.mpr (by simp)
  have hne_1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := ae_iff.mpr (by simp)
  unfold IsSR
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hall_neg, hall_pos, hne_a, hne_1] with v hvneg hvpos hvna hvn1 hvIcc j k hjpos
  have hvIoo : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_ne hvIcc.1 hvna.symm, lt_of_le_of_ne hvIcc.2 hvn1⟩
  rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl <;>
    rcases fin_eq_zero_or_rivalIdx M hm k with rfl | rfl
  · exact le_rfl
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
    by_contra hlt; push Not at hlt
    have hσ_neg : apSigma M p₁ p₂ θstar v < 0 := by unfold apSigma; linarith
    have hcont : ContinuousWithinAt (apSigma M p₁ p₂ θstar) (Iic 1) v :=
      (apSigma_continuousOn M p₁ p₂ θstar).continuousWithinAt hvIcc.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont ((-apSigma M p₁ p₂ θstar v) / 2) (by linarith)
    set r := min (δ / 2) (min (v - M.a) (1 - v))
    have hr_pos : 0 < r := lt_min (by linarith) (lt_min (sub_pos.mpr hvIoo.1) (sub_pos.mpr hvIoo.2))
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show v - r < v by linarith)
    obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show v < v + r by linarith)
    have hgood : GoodNeg (qa, qb) := by
      refine ⟨by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_left (v - M.a) (1 - v)],
              lt_trans hqa2 hqb1,
              by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)],
              fun u hu => ?_⟩
      have hd : dist u v < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hu.1, hu.2]
      have hu1 : u ≤ 1 := by
        linarith [hu.2, min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)]
      have hb := hball hu1 hd
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
    have h0 := hvneg (qa, qb) hgood ⟨hqa2.le, hqb1.le⟩
    linarith
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
    by_contra hlt; push Not at hlt
    have hσ_pos : 0 < apSigma M p₁ p₂ θstar v := by unfold apSigma; linarith
    have hcont : ContinuousWithinAt (apSigma M p₁ p₂ θstar) (Iic 1) v :=
      (apSigma_continuousOn M p₁ p₂ θstar).continuousWithinAt hvIcc.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (apSigma M p₁ p₂ θstar v / 2) (by linarith)
    set r := min (δ / 2) (min (v - M.a) (1 - v))
    have hr_pos : 0 < r := lt_min (by linarith) (lt_min (sub_pos.mpr hvIoo.1) (sub_pos.mpr hvIoo.2))
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show v - r < v by linarith)
    obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show v < v + r by linarith)
    have hgood : GoodPos (qa, qb) := by
      refine ⟨by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_left (v - M.a) (1 - v)],
              lt_trans hqa2 hqb1,
              by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)],
              fun u hu => ?_⟩
      have hd : dist u v < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hu.1, hu.2]
      have hu1 : u ≤ 1 := by
        linarith [hu.2, min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)]
      have hb := hball hu1 hd
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have h0 := hvpos (qa, qb) hgood ⟨hqa2.le, hqb1.le⟩
    linarith
  · exact le_rfl

/-- **Joint Continuity of Duopoly Asking-Price Continuation Revenue** (Step 2 of Theorem R1.1):
`apRev M hm` is jointly continuous on the compact metric square `APParam × APParam`. -/
theorem apRev_continuous (M : Market) (hm : M.m = 2) :
    Continuous (fun q : APParam × APParam => apRev M hm q.1 q.2) := by
  rw [continuous_iff_seqContinuous]
  intro qs q₀ hq
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  rw [Filter.frequently_atTop] at hfreq
  -- Build strictly increasing subsequence `φ` with `ε ≤ dist (apRev (qs (φ k))) (apRev q₀)`
  have hnext : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (apRev M hm (qs k).1 (qs k).2) (apRev M hm q₀.1 q₀.2) :=
    fun N => by obtain ⟨k, hk, hge⟩ := hfreq N; exact ⟨k, hk, hge⟩
  let φ : ℕ → ℕ := Nat.rec (hnext 0).choose (fun _ prev => (hnext (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext (φ k + 1)).choose_spec.1
  have hφ_far : ∀ k, ε ≤ dist (apRev M hm (qs (φ k)).1 (qs (φ k)).2) (apRev M hm q₀.1 q₀.2) := by
    intro k
    cases k with
    | zero => exact (hnext 0).choose_spec.2
    | succ k => exact (hnext (φ k + 1)).choose_spec.2
  let θs : ℕ → VisitStrategy M := fun k => (exists_duopoly_ap_isSR M hm (qs (φ k)).1 (qs (φ k)).2).choose
  have hSRs : ∀ k, IsSR M (duopolyAPProfile M hm (qs (φ k)).1 (qs (φ k)).2) (θs k) :=
    fun k => (exists_duopoly_ap_isSR M hm (qs (φ k)).1 (qs (φ k)).2).choose_spec
  -- Extract uniformly convergent subsequence of effective distributions via Arzelà–Ascoli!
  obtain ⟨G₀, hG₀, ψ, hψ_mono, hG_lim⟩ :=
    (isCompact_effDistSet M).isSeqCompact (fun k => effDistToC_mem M (θs k) 0)
  have hq_sub : Tendsto (fun k => qs (φ (ψ k))) atTop (𝓝 q₀) :=
    hq.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hp1 : Tendsto (fun k => (qs (φ (ψ k))).1) atTop (𝓝 q₀.1) :=
    (continuous_fst.tendsto q₀).comp hq_sub
  have hp2 : Tendsto (fun k => (qs (φ (ψ k))).2) atTop (𝓝 q₀.2) :=
    (continuous_snd.tendsto q₀).comp hq_sub
  -- Extract limit strategy `θstar` realizing `G₀` and verify `IsSR`!
  obtain ⟨θstar, hθstar⟩ := exists_visitStrategy_of_effDist M hm hG₀
  have hSRstar : IsSR M (duopolyAPProfile M hm q₀.1 q₀.2) θstar :=
    isSR_of_effDist_limit M hm hp1 hp2 (fun k => hSRs (ψ k)) hG₀ hG_lim (fun v hv => hθstar v hv.2)
  -- Pass to limit in `apRevFormula`!
  have hrev_lim := tendsto_apRevFormula M hp1 (fun k => effDistToC_mem M (θs (ψ k)) 0) hG₀ hG_lim
  have hrev_k_eq : ∀ k, apRevFormula M (qs (φ (ψ k))).1 (extendUnitI (effDistToC M (θs (ψ k)) 0)) =
      apRev M hm (qs (φ (ψ k))).1 (qs (φ (ψ k))).2 := by
    intro k
    rw [← apRev_eq_sellerRev M hm _ _ (hSRs (ψ k)), sellerRev_apMech]
    unfold apRevFormula
    have heq_f : ∀ v ∈ Icc (0 : ℝ) 1, extendUnitI (effDistToC M (θs (ψ k)) 0) v =
        effDist M (θs (ψ k)) 0 v := fun v hv => by rw [extendUnitI_eq hv]; rfl
    rw [heq_f _ ⟨(qs (φ (ψ k))).1.hr0, (qs (φ (ψ k))).1.hr1⟩,
        heq_f _ ⟨(qs (φ (ψ k))).1.hβ0, (qs (φ (ψ k))).1.hβ1⟩]
    dsimp only; congr 1
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le (qs (φ (ψ k))).1.hβ1] at hv; dsimp only
    rw [heq_f v ⟨(qs (φ (ψ k))).1.hβ0.trans hv.1, hv.2⟩]
  have hrev_0_eq : apRevFormula M q₀.1 (extendUnitI G₀) = apRev M hm q₀.1 q₀.2 := by
    rw [← apRev_eq_sellerRev M hm _ _ hSRstar, sellerRev_apMech]
    unfold apRevFormula
    rw [← hθstar _ q₀.1.hr1, ← hθstar _ q₀.1.hβ1]
    dsimp only; congr 1
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le q₀.1.hβ1] at hv; dsimp only
    rw [← hθstar v hv.2]
  have hrev_lim' : Tendsto (fun k => apRev M hm (qs (φ (ψ k))).1 (qs (φ (ψ k))).2) atTop
      (𝓝 (apRev M hm q₀.1 q₀.2)) := by
    rw [← hrev_0_eq]
    exact hrev_lim.congr hrev_k_eq
  have hclose := Metric.tendsto_nhds.mp hrev_lim' ε hε
  obtain ⟨k, hk⟩ := hclose.exists
  linarith [hφ_far (ψ k)]

end DuopolyAPUniqueness

/-! ### Section 5: Theorem S4.1 — No Symmetric Pure Asking-Price Equilibrium at `m = n = 2`, `Uniform[0, 1]` -/

section UniformM2N2Impossibility

/-- The canonical uniform duopoly two-buyer market: `m = 2, n = 2, a = 0, F(v) = v, f(v) = 1` on `[0, 1]`. -/
noncomputable def uniformM2N2 : Market where
  m := 2
  n := 2
  hm := le_rfl
  hn := le_rfl
  a := 0
  ha0 := le_rfl
  ha1 := zero_lt_one
  F := fun v => if v ≤ 0 then 0 else v
  f := fun v => if v < 0 then 0 else 1
  hF_below := fun v hv => by simp [hv]
  hF_a := by simp
  hF_1 := by simp [show ¬ ((1 : ℝ) ≤ 0) by norm_num]
  hf_below := fun v hv => by simp [hv]
  hf_pos := fun v hv => by simp [not_lt.mpr hv.1]
  hf_cont := (continuousOn_const (c := (1 : ℝ))).congr fun v hv => by simp [not_lt.mpr hv.1]
  hF_deriv_within := fun v hv => by
    have hf1 : (if v < 0 then (0 : ℝ) else 1) = 1 := by simp [not_lt.mpr hv.1]
    rw [hf1]
    refine (hasDerivWithinAt_id v (Icc 0 1)).congr (fun u hu => ?_) ?_
    · rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · simp
      · simp [not_le.mpr hgt]
    · rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp
      · simp [not_le.mpr hgt]
  hF_deriv_open := fun v hv => by
    have hf1 : (if v < 0 then (0 : ℝ) else 1) = 1 := by simp [not_lt.mpr hv.1.le]
    rw [hf1]
    refine (hasDerivAt_id v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv.1] with u hu
    simp [not_le.mpr (Set.mem_Ioi.mp hu)]

lemma uniformM2N2_F_eq {v : ℝ} (hv : 0 ≤ v) : uniformM2N2.F v = v := by
  change (if v ≤ 0 then (0 : ℝ) else v) = v
  rcases eq_or_lt_of_le hv with rfl | hgt
  · simp
  · simp [not_le.mpr hgt]

lemma uniformM2N2_f_eq {v : ℝ} (hv : 0 ≤ v) : uniformM2N2.f v = 1 := by
  change (if v < 0 then (0 : ℝ) else 1) = 1
  simp [not_lt.mpr hv]

/-- Closed-form polynomial integrals on `[0, 1]` used throughout Theorem S4.1. -/
private lemma unif_integral_symm_top (w : ℝ) :
    ∫ v in w..1, ((2 : ℝ) * ((1 + v) / 2) - ((1 + v) / 2) ^ 2) =
      (11 / 12 : ℝ) - (3 / 4 * w + 1 / 4 * w ^ 2 - 1 / 12 * w ^ 3) := by
  let H : ℝ → ℝ := fun x => 3 / 4 * x + 1 / 4 * x ^ 2 - 1 / 12 * x ^ 3
  have hd : ∀ x ∈ uIcc w 1,
      HasDerivAt H ((2 : ℝ) * ((1 + x) / 2) - ((1 + x) / 2) ^ 2) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => 3 / 4 * t) (3 / 4) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 1 / 4 * t ^ 2) (1 / 4 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => 1 / 12 * t ^ 3) (1 / 12 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (1 / 12 : ℝ)
    convert (h1.add h2).sub h3 using 1; ring
  have hint : IntervalIntegrable (fun v => (2 : ℝ) * ((1 + v) / 2) - ((1 + v) / 2) ^ 2) volume w 1 :=
    ((continuous_const.mul ((continuous_const.add continuous_id).div_const 2)).sub
      (((continuous_const.add continuous_id).div_const 2).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [H]; ring

private lemma unif_integral_full_top (b₁ w G₀ : ℝ) :
    ∫ v in b₁..w, ((2 : ℝ) * (G₀ + (v - b₁)) - (G₀ + (v - b₁)) ^ 2) =
      ((G₀ + w - b₁) ^ 2 - (G₀ + w - b₁) ^ 3 / 3) - (G₀ ^ 2 - G₀ ^ 3 / 3) := by
  let H : ℝ → ℝ := fun x => (G₀ + (x - b₁)) ^ 2 - (G₀ + (x - b₁)) ^ 3 / 3
  have hd : ∀ x ∈ uIcc b₁ w,
      HasDerivAt H ((2 : ℝ) * (G₀ + (x - b₁)) - (G₀ + (x - b₁)) ^ 2) x := fun x _ => by
    have hg : HasDerivAt (fun t : ℝ => G₀ + (t - b₁)) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const b₁).const_add G₀
    have h1 : HasDerivAt (fun t : ℝ => (G₀ + (t - b₁)) ^ 2) (2 * (G₀ + (x - b₁)) ^ 1 * 1) x :=
      hg.pow 2
    have h2 : HasDerivAt (fun t : ℝ => (G₀ + (t - b₁)) ^ 3 / 3)
        (3 * (G₀ + (x - b₁)) ^ 2 * 1 / 3) x := (hg.pow 3).div_const 3
    convert h1.sub h2 using 1; ring
  have hint : IntervalIntegrable (fun v => (2 : ℝ) * (G₀ + (v - b₁)) - (G₀ + (v - b₁)) ^ 2) volume b₁ w :=
    ((continuous_const.mul (continuous_const.add (continuous_id.sub continuous_const))).sub
      ((continuous_const.add (continuous_id.sub continuous_const)).pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [H]; ring

/-- Closed-form symmetric baseline revenue `R₀(r, β)` on `uniformM2N2`. -/
noncomputable def unifR0 (r β : ℝ) : ℝ :=
  (1 + 6 * r - 3 * r ^ 2 - 3 * r ^ 3 - 3 * β * r ^ 2 + 3 * β ^ 2 * r - β ^ 3) / 12

lemma unif_apRev_symm (p : APParam) :
    apRev uniformM2N2 rfl p p = unifR0 p.r p.β := by
  have hSR : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p p) (uniformVisit uniformM2N2) := by
    unfold IsSR
    filter_upwards with v j k _
    have hG : effDist uniformM2N2 (uniformVisit uniformM2N2) j =
        effDist uniformM2N2 (uniformVisit uniformM2N2) k := by
      ext u; unfold effDist; rfl
    have hprof : duopolyAPProfile uniformM2N2 rfl p p j = duopolyAPProfile uniformM2N2 rfl p p k := by
      unfold duopolyAPProfile; split_ifs <;> rfl
    rw [hG, hprof]
  rw [← apRev_eq_sellerRev uniformM2N2 rfl p p hSR, sellerRev_apMech]
  unfold apRevFormula
  have hG : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 (uniformVisit uniformM2N2) 0 v = (1 + v) / 2 := by
    intro v hv
    rw [effDist_uniformVisit uniformM2N2 0 hv.2]
    unfold Market.A
    rw [uniformM2N2_F_eq hv.1]
    change (1 : ℝ) - (1 - v) / (2 : ℕ) = (1 + v) / 2
    push_cast; ring
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]
    simp [Finset.sum_range_succ]; ring
  rw [hG p.r ⟨p.hr0, p.hr1⟩, hG p.β ⟨p.hβ0, p.hβ1⟩, hpool]
  have hint : ∫ v in p.β..1,
        ((uniformM2N2.n : ℝ) * (effDist uniformM2N2 (uniformVisit uniformM2N2) 0 v) ^ (uniformM2N2.n - 1) -
          ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 (uniformVisit uniformM2N2) 0 v) ^ uniformM2N2.n) =
      (11 / 12 : ℝ) - (3 / 4 * p.β + 1 / 4 * p.β ^ 2 - 1 / 12 * p.β ^ 3) := by
    rw [← unif_integral_symm_top p.β]
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le p.hβ1] at hv; dsimp only
    rw [hG v ⟨p.hβ0.trans hv.1, hv.2⟩]
    change (2 : ℝ) * ((1 + v) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + v) / 2) ^ 2 = _
    ring
  dsimp only
  rw [hint]
  change (2 : ℝ) * p.r * (((1 + p.r) / 2 + (1 + p.β) / 2) / 2) * ((1 + p.β) / 2 - (1 + p.r) / 2) -
      (2 : ℝ) * (p.β - p.r) * (((1 + p.r) / 2 + (1 + p.β) / 2) / 2) * (1 - (1 + p.β) / 2) + 1 -
      p.β * ((1 + p.β) / 2) ^ 2 - _ = unifR0 p.r p.β
  unfold unifR0; ring

/-- Reusable 3-threshold piecewise-constant visit strategy on `uniformM2N2`. -/
noncomputable def unifStepVisit (c₁ c₂ c₃ α₀ α₁ α₂ α₃ : ℝ)
    (hα₀ : α₀ ∈ Icc (0 : ℝ) 1) (hα₁ : α₁ ∈ Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hα₃ : α₃ ∈ Icc (0 : ℝ) 1) :
    VisitStrategy uniformM2N2 where
  θ := fun j v =>
    let g := if v < c₁ then α₀ else if v < c₂ then α₁ else if v < c₃ then α₂ else α₃
    if j.val = 0 then g else 1 - g
  hmeas := fun j => by
    have hg : Measurable (fun v : ℝ =>
        if v < c₁ then α₀ else if v < c₂ then α₁ else if v < c₃ then α₂ else α₃) :=
      Measurable.ite (measurableSet_Iio) measurable_const
        (Measurable.ite (measurableSet_Iio) measurable_const
          (Measurable.ite (measurableSet_Iio) measurable_const measurable_const))
    by_cases hj : j.val = 0
    · simp only [hj, ite_true]; exact hg
    · simp only [hj, ite_false]; exact measurable_const.sub hg
  hnonneg := fun j v => by
    dsimp only
    by_cases hj : j.val = 0
    · simp only [hj, ite_true]
      split_ifs <;> [exact hα₀.1; exact hα₁.1; exact hα₂.1; exact hα₃.1]
    · simp only [hj, ite_false]
      split_ifs <;> [linarith [hα₀.2]; linarith [hα₁.2]; linarith [hα₂.2]; linarith [hα₃.2]]
  hsum := fun v _ => by
    change ∑ j : Fin 2, (if j.val = 0 then _ else _) = 1
    rw [Fin.sum_univ_two]; simp

lemma effDist_unifStepVisit_zero (c₁ c₂ c₃ α₀ α₁ α₂ α₃ : ℝ)
    (_hc0 : 0 ≤ c₁) (hc12 : c₁ ≤ c₂) (hc23 : c₂ ≤ c₃) (hc31 : c₃ ≤ 1)
    (hα₀ : α₀ ∈ Icc (0 : ℝ) 1) (hα₁ : α₁ ∈ Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hα₃ : α₃ ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    effDist uniformM2N2 (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) 0 v =
      1 - (α₀ * (max v c₁ - v) + α₁ * (max v c₂ - max v c₁) +
           α₂ * (max v c₃ - max v c₂) + α₃ * (1 - max v c₃)) := by
  let θ := unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃
  change 1 - ∫ t in v..1, θ.θ 0 t * uniformM2N2.f t = _
  congr 1
  set a₁ := max v c₁
  set a₂ := max v c₂
  set a₃ := max v c₃
  have h01 : v ≤ a₁ := le_max_left _ _
  have h12 : a₁ ≤ a₂ := max_le_max_left v hc12
  have h23 : a₂ ≤ a₃ := max_le_max_left v hc23
  have h31 : a₃ ≤ 1 := max_le hv.2 hc31
  have hint : ∀ x y, x ≤ 1 → y ≤ 1 → IntervalIntegrable (fun t => θ.θ 0 t * uniformM2N2.f t) volume x y :=
    fun x y hx hy => θ.mul_f_intervalIntegrable 0 hx hy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint v a₁ hv.2 (h12.trans (h23.trans h31)))
        (hint a₁ 1 (h12.trans (h23.trans h31)) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a₁ a₂ (h12.trans (h23.trans h31)) (h23.trans h31))
        (hint a₂ 1 (h23.trans h31) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a₂ a₃ (h23.trans h31) h31)
        (hint a₃ 1 h31 le_rfl)]
  have hpiece : ∀ (x y α : ℝ), x ≤ y →
      (∀ t ∈ Ioo x y, θ.θ 0 t * uniformM2N2.f t = α) →
      ∫ t in x..y, θ.θ 0 t * uniformM2N2.f t = α * (y - x) := by
    intro x y α hxy heq
    rw [intervalIntegral.integral_of_le hxy]
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc x y)), θ.θ 0 t * uniformM2N2.f t = α := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ y := ae_iff.mpr (by simp)
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with t hty hmem
      exact heq t ⟨hmem.1, lt_of_le_of_ne hmem.2 hty⟩
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm]
  have hp0 : ∫ t in v..a₁, θ.θ 0 t * uniformM2N2.f t = α₀ * (a₁ - v) := hpiece v a₁ α₀ h01 fun t ht => by
    have htc1 : t < c₁ := by
      rcases max_cases v c₁ with ⟨h, _⟩ | ⟨h, _⟩
      · exfalso; have := ht.2; dsimp [a₁] at this; rw [h] at this; linarith [ht.1]
      · dsimp [a₁] at ht; rw [h] at ht; exact ht.2
    rw [uniformM2N2_f_eq (hv.1.trans ht.1.le), mul_one]
    simp [θ, unifStepVisit, htc1]
  have hp1 : ∫ t in a₁..a₂, θ.θ 0 t * uniformM2N2.f t = α₁ * (a₂ - a₁) := hpiece a₁ a₂ α₁ h12 fun t ht => by
    have hc1t : ¬ t < c₁ := not_lt.mpr ((le_max_right v c₁).trans ht.1.le)
    have htc2 : t < c₂ := by
      rcases max_cases v c₂ with ⟨h, _⟩ | ⟨h, _⟩
      · exfalso; have hlt : v < v := lt_of_le_of_lt (le_max_left v c₁) (by dsimp [a₁, a₂] at ht; rw [h] at ht; exact lt_trans ht.1 ht.2)
        exact lt_irrefl _ hlt
      · dsimp [a₂] at ht; rw [h] at ht; exact ht.2
    rw [uniformM2N2_f_eq (hv.1.trans (h01.trans ht.1.le)), mul_one]
    simp [θ, unifStepVisit, hc1t, htc2]
  have hp2 : ∫ t in a₂..a₃, θ.θ 0 t * uniformM2N2.f t = α₂ * (a₃ - a₂) := hpiece a₂ a₃ α₂ h23 fun t ht => by
    have hc1t : ¬ t < c₁ := not_lt.mpr (hc12.trans ((le_max_right v c₂).trans ht.1.le))
    have hc2t : ¬ t < c₂ := not_lt.mpr ((le_max_right v c₂).trans ht.1.le)
    have htc3 : t < c₃ := by
      rcases max_cases v c₃ with ⟨h, _⟩ | ⟨h, _⟩
      · exfalso; have hlt : v < v := lt_of_le_of_lt (le_max_left v c₂) (by dsimp [a₂, a₃] at ht; rw [h] at ht; exact lt_trans ht.1 ht.2)
        exact lt_irrefl _ hlt
      · dsimp [a₃] at ht; rw [h] at ht; exact ht.2
    rw [uniformM2N2_f_eq (hv.1.trans ((h01.trans h12).trans ht.1.le)), mul_one]
    simp [θ, unifStepVisit, hc1t, hc2t, htc3]
  have hp3 : ∫ t in a₃..1, θ.θ 0 t * uniformM2N2.f t = α₃ * (1 - a₃) := hpiece a₃ 1 α₃ h31 fun t ht => by
    have hc1t : ¬ t < c₁ := not_lt.mpr ((hc12.trans hc23).trans ((le_max_right v c₃).trans ht.1.le))
    have hc2t : ¬ t < c₂ := not_lt.mpr (hc23.trans ((le_max_right v c₃).trans ht.1.le))
    have hc3t : ¬ t < c₃ := not_lt.mpr ((le_max_right v c₃).trans ht.1.le)
    rw [uniformM2N2_f_eq (hv.1.trans (((h01.trans h12).trans h23).trans ht.1.le)), mul_one]
    simp [θ, unifStepVisit, hc1t, hc2t, hc3t]
  rw [hp0, hp1, hp2, hp3]; ring

/-- Sufficient condition for `unifStepVisit` to be `IsSR` for `(p₁, p₂)`: verify the sign of `σ`
on each of the four open intervals `(0, c₁)`, `(c₁, c₂)`, `(c₂, c₃)`, `(c₃, 1)`. -/
lemma isSR_unifStepVisit (p₁ p₂ : APParam) (c₁ c₂ c₃ α₀ α₁ α₂ α₃ : ℝ)
    (hα₀ : α₀ ∈ Icc (0 : ℝ) 1) (hα₁ : α₁ ∈ Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hα₃ : α₃ ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ v ∈ Ioo (0 : ℝ) c₁, (0 < α₀ → 0 ≤ apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v) ∧
      (α₀ < 1 → apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v ≤ 0))
    (h1 : ∀ v ∈ Ioo c₁ c₂, (0 < α₁ → 0 ≤ apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v) ∧
      (α₁ < 1 → apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v ≤ 0))
    (h2 : ∀ v ∈ Ioo c₂ c₃, (0 < α₂ → 0 ≤ apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v) ∧
      (α₂ < 1 → apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v ≤ 0))
    (h3 : ∀ v ∈ Ioo c₃ 1, (0 < α₃ → 0 ≤ apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v) ∧
      (α₃ < 1 → apSigma uniformM2N2 p₁ p₂ (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) v ≤ 0)) :
    IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p₁ p₂)
      (unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃) := by
  let θ := unifStepVisit c₁ c₂ c₃ α₀ α₁ α₂ α₃ hα₀ hα₁ hα₂ hα₃
  have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := ae_iff.mpr (by simp)
  have hne1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := ae_iff.mpr (by simp)
  have hnec1 : ∀ᵐ v : ℝ ∂volume, v ≠ c₁ := ae_iff.mpr (by simp)
  have hnec2 : ∀ᵐ v : ℝ ∂volume, v ≠ c₂ := ae_iff.mpr (by simp)
  have hnec3 : ∀ᵐ v : ℝ ∂volume, v ≠ c₃ := ae_iff.mpr (by simp)
  unfold IsSR
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hne0, hne1, hnec1, hnec2, hnec3] with v hv0 hv1 hvc1 hvc2 hvc3 hvIcc j k hjpos
  have hv_gt0 : 0 < v := lt_of_le_of_ne hvIcc.1 hv0.symm
  have hv_lt1 : v < 1 := lt_of_le_of_ne hvIcc.2 hv1
  have hcheck : (0 < θ.θ 0 v → 0 ≤ apSigma uniformM2N2 p₁ p₂ θ v) ∧
      (θ.θ 0 v < 1 → apSigma uniformM2N2 p₁ p₂ θ v ≤ 0) := by
    by_cases hlt1 : v < c₁
    · simpa [θ, unifStepVisit, hlt1] using h0 v ⟨hv_gt0, hlt1⟩
    · have hgt1 : c₁ < v := lt_of_le_of_ne (le_of_not_gt hlt1) hvc1.symm
      by_cases hlt2 : v < c₂
      · simpa [θ, unifStepVisit, hlt1, hlt2] using h1 v ⟨hgt1, hlt2⟩
      · have hgt2 : c₂ < v := lt_of_le_of_ne (le_of_not_gt hlt2) hvc2.symm
        by_cases hlt3 : v < c₃
        · simpa [θ, unifStepVisit, hlt1, hlt2, hlt3] using h2 v ⟨hgt2, hlt3⟩
        · have hgt3 : c₃ < v := lt_of_le_of_ne (le_of_not_gt hlt3) hvc3.symm
          simpa [θ, unifStepVisit, hlt1, hlt2, hlt3] using h3 v ⟨hgt3, hv_lt1⟩
  rcases fin_eq_zero_or_rivalIdx uniformM2N2 rfl j with rfl | rfl <;>
    rcases fin_eq_zero_or_rivalIdx uniformM2N2 rfl k with rfl | rfl
  · exact le_rfl
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero uniformM2N2))]
    have h := hcheck.1 hjpos; unfold apSigma at h; linarith
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero uniformM2N2))]
    have hsum := duopoly_theta_sum uniformM2N2 rfl θ hvIcc
    have h := hcheck.2 (by linarith); unfold apSigma at h; linarith
  · exact le_rfl

private lemma tendsto_comp_prod₂ {f : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {a₁ a₂ : ℝ} {l : Filter ℝ}
    (hf : Continuous f) (hg₁ : Tendsto g₁ l (𝓝 a₁)) (hg₂ : Tendsto g₂ l (𝓝 a₂)) :
    Tendsto (fun x => f (g₁ x, g₂ x)) l (𝓝 (f (a₁, a₂))) :=
  (hf.tendsto (a₁, a₂)).comp (hg₁.prodMk_nhds hg₂)

private lemma tendsto_comp_prod₃ {f : ℝ × ℝ × ℝ → ℝ} {g₁ g₂ g₃ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} {l : Filter ℝ}
    (hf : Continuous f) (hg₁ : Tendsto g₁ l (𝓝 a₁)) (hg₂ : Tendsto g₂ l (𝓝 a₂))
    (hg₃ : Tendsto g₃ l (𝓝 a₃)) :
    Tendsto (fun x => f (g₁ x, g₂ x, g₃ x)) l (𝓝 (f (a₁, a₂, a₃))) :=
  (hf.tendsto (a₁, a₂, a₃)).comp (hg₁.prodMk_nhds (hg₂.prodMk_nhds hg₃))

private noncomputable def Q1Poly (r β s a e : ℝ) : ℝ :=
  (1 / 2 : ℝ) * e + (1 / 4 : ℝ) * s + (-1 / 2 : ℝ) * s * e + (-1 / 2 : ℝ) * s * a * e +
  (-1 / 2 : ℝ) * s ^ 2 * a * e + (-1 : ℝ) * s ^ 2 * a ^ 2 * e + (1 / 4 : ℝ) * β * e +
  (-1 / 2 : ℝ) * β * a + (-1 / 2 : ℝ) * β * s + (-1 / 4 : ℝ) * β * s * e +
  (-1 / 2 : ℝ) * β * s * a + (-1 / 2 : ℝ) * β * s * a * e + (1 / 4 : ℝ) * β ^ 2 +
  (1 / 2 : ℝ) * β ^ 2 * a + (-1 / 2 : ℝ) * r + (-1 / 4 : ℝ) * r * e + (-1 / 2 : ℝ) * r * a +
  (-1 / 4 : ℝ) * r * s * e + (-1 / 2 : ℝ) * r * s * a + (-1 : ℝ) * r * s * a * e +
  (-1 : ℝ) * r * s * a ^ 2 + (-1 / 2 : ℝ) * r * β + (-1 / 4 : ℝ) * r * β * e +
  (-1 / 2 : ℝ) * r * β * a + (-1 / 4 : ℝ) * r ^ 2 + (-1 / 4 : ℝ) * r ^ 2 * e + (-1 : ℝ) * r ^ 2 * a

private lemma pure_ap_fail_B1_exists_params (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : 0 < p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r) :
    ∃ s u ε : ℝ,
      0 < s ∧ s < u ∧ u < (p.β - p.r) / 2 ∧ p.β + s < 1 ∧
      0 < ε ∧ ε < ((p.r + p.β) / 2 + u) - p.r ∧
      (u - s) * ((p.β - p.r) / 2 - u) = s ^ 2 / 2 ∧
      0 < (1 + ((p.r + p.β) / 2 + u) - s) / 2 ∧
      0 < (1 + p.β + p.r - ((p.r + p.β) / 2 + u) + s) / 2 ∧
      ε * ((1 + ((p.r + p.β) / 2 + u) - s) / 2) = (((p.r + p.β) / 2 + u) - p.r) * (u - s) ∧
      0 < Q1Poly p.r p.β s ((u - s) / s) (ε / s) := by
  set r := p.r
  set β := p.β
  set d := (β - r) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let uf : ℝ → ℝ := fun s => (d + s - Real.sqrt (d ^ 2 - 2 * d * s - s ^ 2)) / 2
  let duf : ℝ → ℝ := fun s => uf s - s
  let cf : ℝ → ℝ := fun s => (r + β) / 2 + uf s
  let x1f : ℝ → ℝ := fun s => (1 + cf s - s) / 2
  let x2f : ℝ → ℝ := fun s => (1 + β + r - cf s + s) / 2
  let epf : ℝ → ℝ := fun s => (cf s - r) * (uf s - s) / x1f s
  have hdisc_lim : Tendsto (fun s => d ^ 2 - 2 * d * s - s ^ 2) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    have hc : Continuous (fun s : ℝ => d ^ 2 - 2 * d * s - s ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hid0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsqrt_lim : Tendsto (fun s => Real.sqrt (d ^ 2 - 2 * d * s - s ^ 2)) (𝓝[>] 0) (𝓝 d) := by
    simpa [Function.comp_def, Real.sqrt_sq hd_pos.le] using
      (Real.continuous_sqrt.tendsto (d ^ 2)).comp hdisc_lim
  have huf_lim : Tendsto uf (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := d)).add hid0).sub hsqrt_lim).div_const 2
    simpa [uf] using h
  have hduf_div_lim : Tendsto (fun s => duf s / s) (𝓝[>] 0) (𝓝 0) := by
    have hlim2 : Tendsto (fun s : ℝ => s / (2 * (d - uf s))) (𝓝[>] 0) (𝓝 0) := by
      have hden : Tendsto (fun s : ℝ => 2 * (d - uf s)) (𝓝[>] 0) (𝓝 (2 * d)) := by
        simpa using ((tendsto_const_nhds (x := d)).sub huf_lim).const_mul 2
      have h := hid0.div hden (by positivity)
      simpa [Pi.div_def] using h
    refine hlim2.congr' ?_
    have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < d ^ 2 - 2 * d * s - s ^ 2 :=
      hdisc_lim.eventually (Ioi_mem_nhds (sq_pos_of_pos hd_pos))
    have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), uf s < d := huf_lim.eventually (Iio_mem_nhds hd_pos)
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with s hs hdisc hlt_d
    have hquad : (uf s - s) * (d - uf s) = s ^ 2 / 2 := by
      dsimp only [uf]
      have hsq : Real.sqrt (d ^ 2 - 2 * d * s - s ^ 2) ^ 2 = d ^ 2 - 2 * d * s - s ^ 2 :=
        Real.sq_sqrt hdisc.le
      nlinarith [hsq]
    have hne1 : (d - uf s) ≠ 0 := (sub_pos.mpr hlt_d).ne'
    have hne2 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    dsimp only [duf]
    rw [div_eq_div_iff (by positivity : 2 * (d - uf s) ≠ 0) hne2]
    linarith [hquad]
  have hx1_lim : Tendsto x1f (𝓝[>] 0) (𝓝 ((2 + r + β) / 4)) := by
    have hc : Tendsto cf (𝓝[>] 0) (𝓝 ((r + β) / 2)) := by
      simpa [cf] using (tendsto_const_nhds (x := (r + β) / 2)).add huf_lim
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hc).sub hid0).div_const 2
    convert h using 2; ring
  have hepf_div_lim : Tendsto (fun s => epf s / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto cf (𝓝[>] 0) (𝓝 ((r + β) / 2)) := by
      simpa [cf] using (tendsto_const_nhds (x := (r + β) / 2)).add huf_lim
    have hx1_pos : (0 : ℝ) < (2 + r + β) / 4 := by linarith [p.hr0, p.hβ0]
    have h := ((hc.sub (tendsto_const_nhds (x := r))).mul hduf_div_lim).div hx1_lim hx1_pos.ne'
    simp only [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    dsimp only [Pi.div_def, epf, duf]; ring
  have hQ1_lim : Tendsto (fun s => Q1Poly r β s (duf s / s) (epf s / s)) (𝓝[>] 0)
      (𝓝 ((β ^ 2 - 2 * r * β - r ^ 2 - 2 * r) / 4)) := by
    have hcont : Continuous (fun q : ℝ × ℝ × ℝ => Q1Poly r β q.1 q.2.1 q.2.2) := by
      unfold Q1Poly; fun_prop
    have h := tendsto_comp_prod₃ hcont hid0 hduf_div_lim hepf_div_lim
    have hval : Q1Poly r β 0 0 0 = (β ^ 2 - 2 * r * β - r ^ 2 - 2 * r) / 4 := by
      unfold Q1Poly; ring
    rwa [hval] at h
  have hev_Q1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < Q1Poly r β s (duf s / s) (epf s / s) :=
    hQ1_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_disc : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < d ^ 2 - 2 * d * s - s ^ 2 :=
    hdisc_lim.eventually (Ioi_mem_nhds (sq_pos_of_pos hd_pos))
  have hev_u_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), uf s < d := huf_lim.eventually (Iio_mem_nhds hd_pos)
  have hev_u_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(d / 2) < uf s := huf_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_s_β1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), β + s < 1 := by
    have h : Tendsto (fun s : ℝ => β + s) (𝓝[>] 0) (𝓝 β) := by
      simpa using (tendsto_const_nhds (x := β)).add hid0
    exact h.eventually (Iio_mem_nhds hβ1)
  have hev_x1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < x1f s :=
    hx1_lim.eventually (Ioi_mem_nhds (by linarith [p.hr0, p.hβ0]))
  have hev_x2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < x2f s := by
    have hx2_lim : Tendsto x2f (𝓝[>] 0) (𝓝 ((2 + r + β) / 4)) := by
      have hc : Tendsto cf (𝓝[>] 0) (𝓝 ((r + β) / 2)) := by
        simpa [cf] using (tendsto_const_nhds (x := (r + β) / 2)).add huf_lim
      have h := (((tendsto_const_nhds (x := 1 + β + r)).sub hc).add hid0).div_const 2
      convert h using 2; ring
    exact hx2_lim.eventually (Ioi_mem_nhds (by linarith [p.hr0, p.hβ0]))
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hall := hev_pos.and (hev_Q1.and (hev_disc.and (hev_u_lt.and (hev_u_gt.and (hev_s_β1.and (hev_x1.and hev_x2))))))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hs0, hQ1_pos, hdisc, hu_lt_d, hu_gt, hβs_lt1, hx1_pos, hx2_pos⟩ := hall.exists
  have hquad : (uf s - s) * (d - uf s) = s ^ 2 / 2 := by
    dsimp only [uf]
    have hsq : Real.sqrt (d ^ 2 - 2 * d * s - s ^ 2) ^ 2 = d ^ 2 - 2 * d * s - s ^ 2 :=
      Real.sq_sqrt hdisc.le
    nlinarith [hsq]
  have hs_lt_u : s < uf s := by
    have : 0 < (uf s - s) * (d - uf s) := by rw [hquad]; positivity
    have := pos_of_mul_pos_left this (sub_pos.mpr hu_lt_d).le; linarith
  have hcr_pos : 0 < cf s - r := by dsimp [cf, d] at hu_gt ⊢; linarith
  have hε_pos : 0 < epf s := div_pos (mul_pos hcr_pos (sub_pos.mpr hs_lt_u)) hx1_pos
  have hε_lt : epf s < cf s - r := by
    dsimp [epf]
    rw [div_lt_iff₀ hx1_pos]
    have hx_lt : uf s - s < x1f s := by dsimp [x1f, x2f, cf] at hx2_pos ⊢; linarith
    exact mul_lt_mul_of_pos_left hx_lt hcr_pos
  have hε_eq : epf s * x1f s = (cf s - r) * (uf s - s) := div_mul_cancel₀ _ hx1_pos.ne'
  exact ⟨s, uf s, epf s, hs0, hs_lt_u, hu_lt_d, hβs_lt1, hε_pos, hε_lt, hquad, hx1_pos, hx2_pos, hε_eq, hQ1_pos⟩

/-- Case B1 of Theorem S4.1: `0 ≤ r < β < 1` with `C(r, β) = β² - 2rβ - r² - 2r > 0`
(nudge `r₁ = r + ε`, `β₁ = β`). -/
private lemma pure_ap_fail_interior_C_pos (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : 0 < p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r) :
    ∃ (p' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' ∧
      apRev uniformM2N2 rfl p p < sellerRev uniformM2N2 (apMech p') θ' 0 := by
  set r := p.r
  set β := p.β
  set d := (β - r) / 2
  obtain ⟨s, u, ε, hs0, hs_lt_u, hu_lt_d, hβs_lt1, hε_pos, hε_lt, hquad, hx1_pos, hx2_pos, hε_eq, hQ1_pos⟩ :=
    pure_ap_fail_B1_exists_params p hrβ hβ1 hC
  change u < d at hu_lt_d
  change β + s < 1 at hβs_lt1
  set c := (r + β) / 2 + u
  set x₁ := (1 + c - s) / 2
  set x₂ := (1 + β + r - c + s) / 2
  have hx_diff : x₁ - x₂ = u - s := by dsimp [x₁, x₂, c]; ring
  have hβc_eq : β - c = d - u := by dsimp [c, d]; ring
  have hcβ_lt : c < β := by linarith
  have hr1_0 : 0 ≤ r + ε := by linarith [p.hr0]
  have hr1_β : r + ε ≤ β := by linarith
  let p' : APParam := APParam.mk (r + ε) β hr1_0 hr1_β p.hβ1
  let θ' := unifStepVisit c (β + s) 1 0 1 (1 / 2) (1 / 2)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hF1 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' 0 v =
      if v ≤ c then (1 + 2 * c - β - s) / 2
      else if v ≤ β + s then (1 + 2 * v - β - s) / 2
      else (1 + v) / 2 := by
    intro v hv
    rw [effDist_unifStepVisit_zero c (β + s) 1 0 1 (1 / 2) (1 / 2)
        (by linarith [p.hr0]) (by linarith) hβs_lt1.le le_rfl _ _ _ _ hv]
    split_ifs with h1 h2
    · rw [max_eq_right h1, max_eq_right (h1.trans (by linarith)), max_eq_right hv.2]; ring
    · push Not at h1
      rw [max_eq_left h1.le, max_eq_right h2, max_eq_right hv.2]; ring
    · push Not at h1 h2
      rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_right hv.2]; ring
  have hF2 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) v =
      if v ≤ c then (1 + 2 * v - 2 * c + β + s) / 2
      else if v ≤ β + s then (1 + β + s) / 2
      else (1 + v) / 2 := by
    intro v hv
    have hsum := duopoly_effDist_sum uniformM2N2 rfl θ' hv.2
    rw [uniformM2N2_F_eq hv.1, hF1 v hv] at hsum
    split_ifs at hsum ⊢ <;> linarith
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]; simp [Finset.sum_range_succ]; ring
  have hp'r : p'.r = r + ε := rfl
  have hp'β : p'.β = β := rfl
  have hx1_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' 0 p'.r) (effDist uniformM2N2 θ' 0 p'.β) = x₁ := by
    rw [hpool, hp'r, hp'β, hF1 (r + ε) ⟨hr1_0, hr1_β.trans p.hβ1⟩, hF1 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show r + ε ≤ c by linarith, ↓reduceIte, show ¬ β ≤ c by linarith, show β ≤ β + s by linarith]
    dsimp [x₁]; ring
  have hx2_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.r)
      (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.β) = x₂ := by
    rw [hpool, hF2 r ⟨p.hr0, p.hr1⟩, hF2 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show r ≤ c by linarith, ↓reduceIte, show ¬ β ≤ c by linarith, show β ≤ β + s by linarith]
    dsimp [x₂]; ring
  have hindiff_c : (c - (r + ε)) * x₁ = (c - r) * x₂ := by
    have h2 : (c - (r + ε)) * x₁ = (c - r) * x₁ - ε * x₁ := by ring
    rw [h2, hε_eq, ← hx_diff]; ring
  -- Check `IsSR` for `θ'`!
  have hSR' : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' := by
    have hσ_above_β : ∀ v ∈ Icc β (β + s),
        apSigma uniformM2N2 p' p θ' v = (β + s - v) ^ 2 / 2 := by
      intro v hv
      unfold apSigma
      have hv1 : v ≤ 1 := hv.2.trans hβs_lt1.le
      rw [surplus_apMech_ge_β uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
            (fun _ h => effDist_nonneg θ' 0 h) (hp'β ▸ hv.1) hv1,
          surplus_apMech_ge_β uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
            (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hv.1 hv1,
          hx1_eq, hx2_eq, hp'r, hp'β]
      have hpow1 : ∀ t : ℝ, t ^ (uniformM2N2.n - 1) = t := fun t => pow_one t
      simp_rw [hpow1]
      have hi1 : IntervalIntegrable (effDist uniformM2N2 θ' 0) volume β v :=
        ((effDist_continuousOn θ' 0).mono (fun _ (ht : _ ∈ Icc β v) => ht.2.trans hv1)).intervalIntegrable_of_Icc hv.1
      have hi2 : IntervalIntegrable (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) volume β v :=
        ((effDist_continuousOn θ' (rivalIdx uniformM2N2)).mono
          (fun _ (ht : _ ∈ Icc β v) => ht.2.trans hv1)).intervalIntegrable_of_Icc hv.1
      have hint_diff : (∫ t in β..v, effDist uniformM2N2 θ' 0 t) -
          (∫ t in β..v, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) t) =
          ((β + s - v) ^ 2 - s ^ 2) / 2 := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hcongr : ∫ t in β..v, (effDist uniformM2N2 θ' 0 t -
              effDist uniformM2N2 θ' (rivalIdx uniformM2N2) t) =
            ∫ t in β..v, (t - (β + s)) := by
          apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hv.1] at ht; dsimp only
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨p.hβ0.trans ht.1, ht.2.trans hv1⟩
          rw [hF1 t ht01, hF2 t ht01]
          simp only [show ¬ t ≤ c by linarith [hcβ_lt, ht.1], ↓reduceIte, show t ≤ β + s by linarith [ht.2, hv.2]]
          ring
        rw [hcongr]
        let H : ℝ → ℝ := fun x => (x - (β + s)) ^ 2 / 2
        have hd : ∀ x ∈ uIcc β v, HasDerivAt H (x - (β + s)) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => (t - (β + s)) ^ 2 / 2)
              (2 * (x - (β + s)) ^ 1 * 1 / 2) x :=
            (((hasDerivAt_id x).sub_const (β + s)).pow 2).div_const 2
          convert h1 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
        dsimp [H]; ring
      have hbase_β : (β - (r + ε)) * x₁ - (β - r) * x₂ = s ^ 2 / 2 := by
        have h1 : (β - (r + ε)) * x₁ - (β - r) * x₂ =
            ((c - (r + ε)) * x₁ - (c - r) * x₂) + (β - c) * (x₁ - x₂) := by ring
        rw [h1, show (c - (r + ε)) * x₁ - (c - r) * x₂ = 0 by linarith, zero_add, hβc_eq, hx_diff, mul_comm, hquad]
      linarith
    apply isSR_unifStepVisit
    · intro v hv
      refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      unfold apSigma
      rcases le_or_gt v r with hvr | hrv
      · rw [surplus_zero_of_le_r uniformM2N2 (apMech p') _ hv.1.le (by rw [apMech_r, hp'r]; linarith),
            surplus_zero_of_le_r uniformM2N2 (apMech p) _ hv.1.le (by rw [apMech_r]; exact hvr), sub_self]
      · rw [surplus_apMech_in_pool uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
              (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hrv.le (hv.2.le.trans hcβ_lt.le), hx2_eq]
        rcases le_or_gt v (r + ε) with hvr1 | hr1v
        · rw [surplus_zero_of_le_r uniformM2N2 (apMech p') _ hv.1.le (by rw [apMech_r, hp'r]; exact hvr1)]
          have : 0 ≤ (v - r) * x₂ := mul_nonneg (sub_nonneg.mpr hrv.le) hx2_pos.le
          linarith
        · rw [surplus_apMech_in_pool uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
                (fun _ h => effDist_nonneg θ' 0 h) (hp'r ▸ hr1v.le) (hp'β ▸ hv.2.le.trans hcβ_lt.le), hx1_eq, hp'r]
          have h1 : (v - (r + ε)) * x₁ - (v - r) * x₂ =
              ((c - (r + ε)) * x₁ - (c - r) * x₂) - (c - v) * (x₁ - x₂) := by ring
          have h2 : 0 ≤ (c - v) * (x₁ - x₂) := mul_nonneg (sub_nonneg.mpr hv.2.le) (by linarith [hx_diff, hs_lt_u])
          linarith
    · intro v hv
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      rcases le_or_gt v β with hvβ | hβv
      · unfold apSigma
        rw [surplus_apMech_in_pool uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
              (fun _ h => effDist_nonneg θ' 0 h) (by rw [hp'r]; linarith [hv.1]) (hp'β ▸ hvβ),
            surplus_apMech_in_pool uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
              (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) (by linarith [hv.1]) hvβ,
            hx1_eq, hx2_eq, hp'r]
        have h1 : (v - (r + ε)) * x₁ - (v - r) * x₂ =
            ((c - (r + ε)) * x₁ - (c - r) * x₂) + (v - c) * (x₁ - x₂) := by ring
        have h2 : 0 ≤ (v - c) * (x₁ - x₂) := mul_nonneg (sub_nonneg.mpr hv.1.le) (by linarith [hx_diff, hs_lt_u])
        linarith
      · rw [hσ_above_β v ⟨hβv.le, hv.2.le⟩]; positivity
    · intro v hv
      have hσ_eq0 : apSigma uniformM2N2 p' p θ' v = 0 := by
        have hsub := apSigma_sub uniformM2N2 p' p θ' hβs_lt1.le hv.2.le
        have h0 := hσ_above_β (β + s) ⟨by linarith, le_rfl⟩
        rw [sub_self, zero_pow two_ne_zero, zero_div] at h0
        have hint0 : ∫ t in (β + s)..v, (alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
            alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t) = 0 := by
          have hc : ∀ t ∈ uIcc (β + s) v,
              alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
              alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t = 0 := by
            intro t ht; rw [uIcc_of_le hv.1.le] at ht
            have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [p.hβ0, ht.1], ht.2.trans hv.2.le⟩
            rw [alloc_apMech_ge_β uniformM2N2 p' _ (by change β ≤ t; linarith [ht.1]),
                alloc_apMech_ge_β uniformM2N2 p _ (by linarith [ht.1]),
                hF1 t ht01, hF2 t ht01]
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · simp only [show ¬ β + s ≤ c by linarith, le_rfl, ↓reduceIte]; ring
            · simp only [show ¬ t ≤ c by linarith, show ¬ t ≤ β + s by linarith, ↓reduceIte]; ring
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
        linarith
      exact ⟨fun _ => hσ_eq0.ge, fun _ => hσ_eq0.le⟩
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
  refine ⟨p', θ', hSR', ?_⟩
  rw [unif_apRev_symm, sellerRev_apMech]
  unfold apRevFormula
  have hGr1 : effDist uniformM2N2 θ' 0 p'.r = (1 + r + s + 2 * (u - s)) / 2 := by
    change effDist uniformM2N2 θ' 0 (r + ε) = _
    rw [hF1 (r + ε) ⟨hr1_0, hr1_β.trans p.hβ1⟩]
    simp only [show r + ε ≤ c by linarith, ↓reduceIte]
    dsimp [c]; ring
  have hGβ1 : effDist uniformM2N2 θ' 0 p'.β = (1 + β - s) / 2 := by
    change effDist uniformM2N2 θ' 0 β = _
    rw [hF1 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show ¬ β ≤ c by linarith, show β ≤ β + s by linarith, ↓reduceIte]; ring
  have hint_top : ∫ v in p'.β..1,
        ((uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
          ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) =
      ((((1 + β - s) / 2 + (β + s) - β) ^ 2 - ((1 + β - s) / 2 + (β + s) - β) ^ 3 / 3) -
        (((1 + β - s) / 2) ^ 2 - ((1 + β - s) / 2) ^ 3 / 3)) +
      ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)) := by
    change ∫ v in β..1, _ = _
    have hi_a : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume β (β + s) :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc β (β + s)) => hv.2.trans hβs_lt1.le)).intervalIntegrable_of_Icc (by linarith)
    have hi_b : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume (β + s) 1 :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc (β + s) 1) => hv.2)).intervalIntegrable_of_Icc hβs_lt1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
        ← unif_integral_full_top β (β + s) ((1 + β - s) / 2), ← unif_integral_symm_top (β + s)]
    congr 1
    · apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le (by linarith : β ≤ β + s)] at hv; dsimp only
      rw [hF1 v ⟨p.hβ0.trans hv.1, hv.2.trans hβs_lt1.le⟩]
      simp only [show ¬ v ≤ c by linarith [hcβ_lt, hv.1], hv.2, ↓reduceIte]
      change (2 : ℝ) * ((1 + 2 * v - β - s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + 2 * v - β - s) / 2) ^ 2 = _
      ring
    · apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hβs_lt1.le] at hv; dsimp only
      rw [hF1 v ⟨by linarith [p.hβ0, hv.1], hv.2⟩]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp only [show ¬ β + s ≤ c by linarith, le_rfl, ↓reduceIte]
        change (2 : ℝ) * ((1 + 2 * (β + s) - β - s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + 2 * (β + s) - β - s) / 2) ^ 2 = _
        ring
      · simp only [show ¬ v ≤ c by linarith, show ¬ v ≤ β + s by linarith, ↓reduceIte]
        change (2 : ℝ) * ((1 + v) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + v) / 2) ^ 2 = _
        ring
  rw [hGr1, hGβ1, hpool]
  dsimp only
  rw [hint_top]
  have hdiff_eq : ((2 : ℝ) * (r + ε) * (((1 + r + s + 2 * (u - s)) / 2 + (1 + β - s) / 2) / 2) *
          ((1 + β - s) / 2 - (1 + r + s + 2 * (u - s)) / 2) -
        (2 : ℝ) * (β - (r + ε)) * (((1 + r + s + 2 * (u - s)) / 2 + (1 + β - s) / 2) / 2) *
          (1 - (1 + β - s) / 2) + 1 - β * ((1 + β - s) / 2) ^ 2 -
        (((((1 + β - s) / 2 + (β + s) - β) ^ 2 - ((1 + β - s) / 2 + (β + s) - β) ^ 3 / 3) -
          (((1 + β - s) / 2) ^ 2 - ((1 + β - s) / 2) ^ 3 / 3)) +
        ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)))) -
      unifR0 r β = s * Q1Poly r β s ((u - s) / s) (ε / s) := by
    unfold Q1Poly unifR0; field_simp [hs0.ne']; ring
  have hprod_pos : 0 < s * Q1Poly r β s ((u - s) / s) (ε / s) := mul_pos hs0 hQ1_pos
  have hn_eq : (uniformM2N2.n : ℝ) = 2 := by norm_num [uniformM2N2]
  have hpow2 : ∀ t : ℝ, t ^ uniformM2N2.n = t ^ 2 := fun _ => rfl
  rw [hp'r, hp'β, hn_eq, hpow2]
  linarith [hdiff_eq]

private noncomputable def Q2Poly (r β s a e : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * e + (-1 / 4 : ℝ) * s + (-1 / 2 : ℝ) * s * e + (-1 / 2 : ℝ) * s * e ^ 2 +
  (-1 / 2 : ℝ) * s * a * e + (1 / 6 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s ^ 2 * e ^ 2 +
  (1 : ℝ) * s ^ 2 * e ^ 3 + (1 / 2 : ℝ) * s ^ 2 * a * e + (2 : ℝ) * s ^ 2 * a * e ^ 2 +
  (1 : ℝ) * s ^ 2 * a ^ 2 * e + (1 / 4 : ℝ) * β * e + (1 / 2 : ℝ) * β * a +
  (-3 / 4 : ℝ) * β * s * e + (-1 / 2 : ℝ) * β * s * e ^ 2 + (-1 / 2 : ℝ) * β * s * a +
  (-1 / 2 : ℝ) * β * s * a * e + (-1 / 4 : ℝ) * β ^ 2 + (-1 / 2 : ℝ) * β ^ 2 * e +
  (-1 / 2 : ℝ) * β ^ 2 * a + (1 / 2 : ℝ) * r + (3 / 4 : ℝ) * r * e + (1 / 2 : ℝ) * r * a +
  (-3 / 4 : ℝ) * r * s * e + (-2 : ℝ) * r * s * e ^ 2 + (-1 / 2 : ℝ) * r * s * a +
  (-3 : ℝ) * r * s * a * e + (-1 : ℝ) * r * s * a ^ 2 + (1 / 2 : ℝ) * r * β +
  (3 / 4 : ℝ) * r * β * e + (1 / 2 : ℝ) * r * β * a + (1 / 4 : ℝ) * r ^ 2 +
  (5 / 4 : ℝ) * r ^ 2 * e + (1 : ℝ) * r ^ 2 * a

private lemma pure_ap_fail_B2_exists_params (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r < 0) :
    ∃ s u δ ε : ℝ,
      0 < s ∧ s ≤ u ∧ u ≤ 2 * s ∧ s < (p.β - p.r) / 8 ∧ p.β + s < 1 ∧
      0 < δ ∧ (p.β - ((p.r + p.β) / 2 + u)) * δ = s ^ 2 / 2 ∧
      0 < ε ∧ ε < p.r ∧
      1 / 4 < (1 + ((p.r + p.β) / 2 + u) - s) / 2 - δ ∧
      ε * ((1 + ((p.r + p.β) / 2 + u) - s) / 2 - δ) = (((p.r + p.β) / 2 + u) - p.r) * δ ∧
      u - s - δ + ε / 2 = 0 ∧
      0 < Q2Poly p.r p.β s ((u - s) / s) (ε / s) := by
  set r := p.r
  set β := p.β
  have hr_pos : 0 < r := lt_of_le_of_ne p.hr0 fun heq => by
    have h1 : β ^ 2 - 2 * r * β - r ^ 2 - 2 * r = β ^ 2 := by rw [← heq]; ring
    nlinarith [sq_nonneg β]
  set d := (β - r) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let gf : ℝ → ℝ → ℝ := fun s u =>
    let c := (r + β) / 2 + u
    let δ := s ^ 2 / (2 * (d - u))
    let x₂ := (1 + c - s) / 2
    let ε := (c - r) * δ / (x₂ - δ)
    u - s - δ + ε / 2
  have hroot_ex : ∀ s ∈ Ioo (0 : ℝ) (min (d / 4) (min (1 / 16) (min (1 - β) (r / 4)))),
      ∃ u ∈ Icc s (2 * s), gf s u = 0 := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hs_d4 : s < d / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs_16 : s < 1 / 16 := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hden_pos : ∀ u ∈ Icc s (2 * s), 0 < d - u ∧ d / 2 ≤ d - u := fun u hu => by
      constructor <;> linarith [hu.2]
    have hδ_le : ∀ u ∈ Icc s (2 * s), s ^ 2 / (2 * (d - u)) ≤ s ^ 2 / d ∧ s ^ 2 / (2 * (d - u)) ≤ s / 4 := by
      intro u hu
      have hd2 := (hden_pos u hu).2
      have h1 : s ^ 2 / (2 * (d - u)) ≤ s ^ 2 / d :=
        div_le_div_of_nonneg_left (sq_nonneg s) hd_pos (by linarith)
      have h2 : s ^ 2 / d ≤ s / 4 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith
      exact ⟨h1, h1.trans h2⟩
    have hx2_sub_pos : ∀ u ∈ Icc s (2 * s), (1 / 4 : ℝ) < (1 + ((r + β) / 2 + u) - s) / 2 - s ^ 2 / (2 * (d - u)) := by
      intro u hu
      have hδ2 := (hδ_le u hu).2
      linarith [p.hr0, p.hβ0, hu.1]
    have hg_cont : ContinuousOn (gf s) (Icc s (2 * s)) := by
      dsimp only [gf]
      have h1 : ContinuousOn (fun u => s ^ 2 / (2 * (d - u))) (Icc s (2 * s)) :=
        continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun u hu => (mul_pos two_pos (hden_pos u hu).1).ne')
      have h2 : ContinuousOn (fun u => (1 + ((r + β) / 2 + u) - s) / 2 - s ^ 2 / (2 * (d - u))) (Icc s (2 * s)) :=
        (((continuousOn_const.add (continuousOn_const.add continuousOn_id)).sub continuousOn_const).div_const 2).sub h1
      have h3 : ContinuousOn (fun u => ((r + β) / 2 + u - r) * (s ^ 2 / (2 * (d - u))) /
          ((1 + ((r + β) / 2 + u) - s) / 2 - s ^ 2 / (2 * (d - u)))) (Icc s (2 * s)) :=
        ((((continuousOn_const.add continuousOn_id).sub continuousOn_const).mul h1).div h2)
          (fun u hu => (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (hx2_sub_pos u hu)).ne')
      exact (((continuousOn_id.sub continuousOn_const).sub h1).add (h3.div_const 2))
    have hg_lo : gf s s ≤ 0 := by
      dsimp only [gf]
      set δ := s ^ 2 / (2 * (d - s))
      set x₂ := (1 + ((r + β) / 2 + s) - s) / 2
      have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hs_pos) (mul_pos two_pos (by linarith))
      have hx2_δ : 0 < x₂ - δ := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (hx2_sub_pos s ⟨le_rfl, by linarith⟩)
      have hδ_small : δ ≤ s / 4 := (hδ_le s ⟨le_rfl, by linarith⟩).2
      have hnum_le : ((r + β) / 2 + s - r) ≤ 2 * (x₂ - δ) := by
        dsimp [x₂]; linarith [p.hr0, p.hβ0]
      have hε_le : ((r + β) / 2 + s - r) * δ / (x₂ - δ) ≤ 2 * δ := by
        rw [div_le_iff₀ hx2_δ]; nlinarith
      linarith
    have hg_hi : 0 ≤ gf s (2 * s) := by
      dsimp only [gf]
      set δ := s ^ 2 / (2 * (d - 2 * s))
      have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hs_pos) (mul_pos two_pos (by linarith))
      have hδ_small : δ ≤ s / 4 := (hδ_le (2 * s) ⟨by linarith, le_rfl⟩).2
      have hx2_δ : 0 < (1 + ((r + β) / 2 + 2 * s) - s) / 2 - δ :=
        lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (hx2_sub_pos (2 * s) ⟨by linarith, le_rfl⟩)
      have hε_nn : 0 ≤ ((r + β) / 2 + 2 * s - r) * δ / ((1 + ((r + β) / 2 + 2 * s) - s) / 2 - δ) :=
        div_nonneg (mul_nonneg (by linarith) hδ_pos.le) hx2_δ.le
      linarith
    exact intermediate_value_Icc (by linarith : s ≤ 2 * s) hg_cont ⟨hg_lo, hg_hi⟩
  set smax := min (d / 4) (min (1 / 16) (min (1 - β) (r / 4)))
  have hsmax_pos : 0 < smax :=
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (sub_pos.mpr hβ1) (by positivity)))
  let uf : ℝ → ℝ := fun s => if h : s ∈ Ioo 0 smax then (hroot_ex s h).choose else s
  let duf : ℝ → ℝ := fun s => uf s - s
  let δf : ℝ → ℝ := fun s => s ^ 2 / (2 * (d - uf s))
  let cf : ℝ → ℝ := fun s => (r + β) / 2 + uf s
  let x2f : ℝ → ℝ := fun s => (1 + cf s - s) / 2
  let epf : ℝ → ℝ := fun s => (cf s - r) * δf s / (x2f s - δf s)
  have hsmall_bds : ∀ s ∈ Ioo (0 : ℝ) smax,
      uf s ∈ Icc s (2 * s) ∧ gf s (uf s) = 0 ∧
      0 < δf s ∧ δf s ≤ s ^ 2 / d ∧ (1 / 4 : ℝ) < x2f s - δf s ∧
      0 < epf s ∧ epf s ≤ 4 * s ^ 2 / d ∧ |duf s| ≤ 3 * s ^ 2 / d := by
    intro s hs
    have hsp := (hroot_ex s hs).choose_spec
    have hu_eq : uf s = (hroot_ex s hs).choose := by simp only [uf, hs, ↓reduceDIte]
    have hu_mem : uf s ∈ Icc s (2 * s) := hu_eq ▸ hsp.1
    have hgf0 : gf s (uf s) = 0 := hu_eq ▸ hsp.2
    have hs_d4 : s < d / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs_16 : s < 1 / 16 := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hd2 : d / 2 ≤ d - uf s := by linarith [hu_mem.2]
    have hδ_pos : 0 < δf s := div_pos (sq_pos_of_pos hs.1) (mul_pos two_pos (by linarith))
    have hδ_le : δf s ≤ s ^ 2 / d := div_le_div_of_nonneg_left (sq_nonneg s) hd_pos (by linarith)
    have hδ_s4 : δf s ≤ s / 4 := by
      have : s ^ 2 / d ≤ s / 4 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith [hs.1, hs_d4]
      exact hδ_le.trans this
    have hx2_δ : (1 / 4 : ℝ) < x2f s - δf s := by dsimp [x2f, cf]; linarith [p.hr0, p.hβ0, hu_mem.1]
    have hcr_pos : 0 < cf s - r := by dsimp [cf, d]; linarith [hu_mem.1]
    have hcr_le1 : cf s - r ≤ 1 := by dsimp [cf, d]; linarith [p.hr0, p.hβ1, hu_mem.2]
    have hep_pos : 0 < epf s := div_pos (mul_pos hcr_pos hδ_pos) (by linarith)
    have hep_le : epf s ≤ 4 * s ^ 2 / d := by
      dsimp [epf]
      rw [div_le_iff₀ (by linarith : 0 < x2f s - δf s)]
      have h1 : (cf s - r) * δf s ≤ 1 * (s ^ 2 / d) :=
        mul_le_mul hcr_le1 hδ_le hδ_pos.le zero_le_one
      have h2 : (4 * s ^ 2 / d) * (1 / 4) = s ^ 2 / d := by ring
      nlinarith [div_nonneg (sq_nonneg s) hd_pos.le]
    have hdu_eq : duf s = δf s - epf s / 2 := by
      dsimp only [gf] at hgf0; dsimp only [duf, δf, cf, x2f, epf] at hgf0 ⊢; linarith
    have hdu_abs : |duf s| ≤ 3 * s ^ 2 / d := by
      have h4 : 4 * s ^ 2 / d = 4 * (s ^ 2 / d) := by ring
      have h3 : 3 * s ^ 2 / d = 3 * (s ^ 2 / d) := by ring
      rw [hdu_eq, h3, abs_le]; constructor <;> linarith [div_nonneg (sq_nonneg s) hd_pos.le]
    exact ⟨hu_mem, hgf0, hδ_pos, hδ_le, hx2_δ, hep_pos, hep_le, hdu_abs⟩
  have hid0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hduf_div_lim : Tendsto (fun s => duf s / s) (𝓝[>] 0) (𝓝 0) := by
    have hlim_bd : Tendsto (fun s : ℝ => 3 * s / d) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid0.const_mul 3).div_const d
    refine squeeze_zero_norm' ?_ hlim_bd
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < smax := hid0.eventually (Iio_mem_nhds hsmax_pos)
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hlt
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hb := hsmall_bds s ⟨hs_pos, hlt⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    calc |duf s| ≤ 3 * s ^ 2 / d := hb.2.2.2.2.2.2.2
      _ = 3 * s / d * s := by ring
  have hepf_div_lim : Tendsto (fun s => epf s / s) (𝓝[>] 0) (𝓝 0) := by
    have hlim_bd : Tendsto (fun s : ℝ => 4 * s / d) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid0.const_mul 4).div_const d
    refine squeeze_zero_norm' ?_ hlim_bd
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < smax := hid0.eventually (Iio_mem_nhds hsmax_pos)
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hlt
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hb := hsmall_bds s ⟨hs_pos, hlt⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, abs_of_pos hb.2.2.2.2.2.1, div_le_iff₀ hs_pos]
    calc epf s ≤ 4 * s ^ 2 / d := hb.2.2.2.2.2.2.1
      _ = 4 * s / d * s := by ring
  have hQ2_lim : Tendsto (fun s => Q2Poly r β s (duf s / s) (epf s / s)) (𝓝[>] 0)
      (𝓝 (-(β ^ 2 - 2 * r * β - r ^ 2 - 2 * r) / 4)) := by
    have hcont : Continuous (fun q : ℝ × ℝ × ℝ => Q2Poly r β q.1 q.2.1 q.2.2) := by
      unfold Q2Poly; fun_prop
    have h := tendsto_comp_prod₃ hcont hid0 hduf_div_lim hepf_div_lim
    have hval : Q2Poly r β 0 0 0 = -(β ^ 2 - 2 * r * β - r ^ 2 - 2 * r) / 4 := by
      unfold Q2Poly; ring
    rwa [hval] at h
  have hev_Q2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < Q2Poly r β s (duf s / s) (epf s / s) :=
    hQ2_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_smax : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < smax := hid0.eventually (Iio_mem_nhds hsmax_pos)
  have hev_ep_r : ∀ᶠ s in 𝓝[>] (0 : ℝ), 4 * s ^ 2 / d < r := by
    have h : Tendsto (fun s : ℝ => 4 * s ^ 2 / d) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hid0.pow 2).const_mul 4).div_const d
    exact h.eventually (Iio_mem_nhds hr_pos)
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hall := (hev_pos.and hev_Q2).and (hev_smax.and hev_ep_r)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, ⟨⟨hs0, hQ2_pos⟩, hs_lt_smax, hep_lt_r⟩⟩ := hall.exists
  obtain ⟨hu_mem, hgf0, hδ_pos, _, hx2_δ, hep_pos, hep_le, _⟩ := hsmall_bds s ⟨hs0, hs_lt_smax⟩
  have hs_d4 : s < d / 4 := lt_of_lt_of_le hs_lt_smax (min_le_left _ _)
  have hβs_lt1 : β + s < 1 := by
    have : s < 1 - β := lt_of_lt_of_le hs_lt_smax ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hβc_eq : β - ((r + β) / 2 + uf s) = d - uf s := by dsimp [d]; ring
  have hquad : (β - ((r + β) / 2 + uf s)) * δf s = s ^ 2 / 2 := by
    rw [hβc_eq]; dsimp only [δf]
    have hne : d - uf s ≠ 0 := by linarith [hu_mem.2, hs_d4]
    field_simp [hne]
  have hε_eq : epf s * (x2f s - δf s) = (cf s - r) * δf s :=
    div_mul_cancel₀ _ (by linarith)
  exact ⟨s, uf s, δf s, epf s, hs0, hu_mem.1, hu_mem.2, by dsimp [d] at hs_d4; linarith, hβs_lt1,
    hδ_pos, hquad, hep_pos, lt_of_le_of_lt hep_le hep_lt_r, hx2_δ, hε_eq, hgf0, hQ2_pos⟩

/-- Case B2 of Theorem S4.1: `0 ≤ r < β < 1` with `C(r, β) < 0` (forces `r > 0`; nudge `r₁ = r - ε`, `β₁ = β`). -/
private lemma pure_ap_fail_interior_C_neg (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r < 0) :
    ∃ (p' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' ∧
      apRev uniformM2N2 rfl p p < sellerRev uniformM2N2 (apMech p') θ' 0 := by
  set r := p.r
  set β := p.β
  obtain ⟨s, u, δ, ε, hs0, hs_le_u, hu_le_2s, hs_br8, hβs_lt1, hδ_pos, hquad, hep_pos, hep_lt_r,
      hx2_δ, hε_eq, hgf0, hQ2_pos⟩ := pure_ap_fail_B2_exists_params p hrβ hβ1 hC
  change β + s < 1 at hβs_lt1
  set c := (r + β) / 2 + u
  set x₂ := (1 + c - s) / 2
  set x₁ := x₂ - δ
  have hr1_0 : 0 ≤ r - ε := by linarith
  have hr1_β : r - ε ≤ β := by linarith
  have hcβ_lt : c < β := by dsimp [c]; linarith
  have hrc_lt : r < c := by dsimp [c]; linarith
  have hindiff_c : (c - (r - ε)) * x₁ = (c - r) * x₂ := by
    dsimp only [x₁] at hε_eq ⊢; linarith
  have hx1_formula : x₁ = (1 + β + r - c + s - ε) / 2 := by
    dsimp only [x₁, x₂, c]; linarith
  let p' : APParam := APParam.mk (r - ε) β hr1_0 hr1_β p.hβ1
  let θ' := unifStepVisit c (β + s) 1 1 0 (1 / 2) (1 / 2)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hF1 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' 0 v =
      if v ≤ c then (1 + 2 * v - 2 * c + β + s) / 2
      else if v ≤ β + s then (1 + β + s) / 2
      else (1 + v) / 2 := by
    intro v hv
    rw [effDist_unifStepVisit_zero c (β + s) 1 1 0 (1 / 2) (1 / 2)
        (by linarith [p.hr0]) (by linarith) hβs_lt1.le le_rfl _ _ _ _ hv]
    split_ifs with h1 h2
    · rw [max_eq_right h1, max_eq_right (h1.trans (by linarith)), max_eq_right hv.2]; ring
    · push Not at h1
      rw [max_eq_left h1.le, max_eq_right h2, max_eq_right hv.2]; ring
    · push Not at h1 h2
      rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_right hv.2]; ring
  have hF2 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) v =
      if v ≤ c then (1 + 2 * c - β - s) / 2
      else if v ≤ β + s then (1 + 2 * v - β - s) / 2
      else (1 + v) / 2 := by
    intro v hv
    have hsum := duopoly_effDist_sum uniformM2N2 rfl θ' hv.2
    rw [uniformM2N2_F_eq hv.1, hF1 v hv] at hsum
    split_ifs at hsum ⊢ <;> linarith
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]; simp [Finset.sum_range_succ]; ring
  have hp'r : p'.r = r - ε := rfl
  have hp'β : p'.β = β := rfl
  have hx1_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' 0 p'.r) (effDist uniformM2N2 θ' 0 p'.β) = x₁ := by
    rw [hpool, hp'r, hp'β, hF1 (r - ε) ⟨hr1_0, hr1_β.trans p.hβ1⟩, hF1 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show r - ε ≤ c by linarith, ↓reduceIte, show ¬ β ≤ c by linarith, show β ≤ β + s by linarith]
    linarith [hx1_formula]
  have hx2_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.r)
      (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.β) = x₂ := by
    rw [hpool, hF2 r ⟨p.hr0, p.hr1⟩, hF2 β ⟨p.hβ0, p.hβ1⟩]
    simp only [hrc_lt.le, ↓reduceIte, show ¬ β ≤ c by linarith, show β ≤ β + s by linarith]
    dsimp [x₂]; ring
  have hSR' : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' := by
    have hσ_above_β : ∀ v ∈ Icc β (β + s),
        apSigma uniformM2N2 p' p θ' v = -((β + s - v) ^ 2 / 2) := by
      intro v hv
      unfold apSigma
      have hv1 : v ≤ 1 := hv.2.trans hβs_lt1.le
      rw [surplus_apMech_ge_β uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
            (fun _ h => effDist_nonneg θ' 0 h) (hp'β ▸ hv.1) hv1,
          surplus_apMech_ge_β uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
            (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hv.1 hv1,
          hx1_eq, hx2_eq, hp'r, hp'β]
      have hpow1 : ∀ t : ℝ, t ^ (uniformM2N2.n - 1) = t := fun t => pow_one t
      simp_rw [hpow1]
      have hi1 : IntervalIntegrable (effDist uniformM2N2 θ' 0) volume β v :=
        ((effDist_continuousOn θ' 0).mono (fun _ (ht : _ ∈ Icc β v) => ht.2.trans hv1)).intervalIntegrable_of_Icc hv.1
      have hi2 : IntervalIntegrable (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) volume β v :=
        ((effDist_continuousOn θ' (rivalIdx uniformM2N2)).mono
          (fun _ (ht : _ ∈ Icc β v) => ht.2.trans hv1)).intervalIntegrable_of_Icc hv.1
      have hint_diff : (∫ t in β..v, effDist uniformM2N2 θ' 0 t) -
          (∫ t in β..v, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) t) =
          (s ^ 2 - (β + s - v) ^ 2) / 2 := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hcongr : ∫ t in β..v, (effDist uniformM2N2 θ' 0 t -
              effDist uniformM2N2 θ' (rivalIdx uniformM2N2) t) =
            ∫ t in β..v, ((β + s) - t) := by
          apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hv.1] at ht; dsimp only
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨p.hβ0.trans ht.1, ht.2.trans hv1⟩
          rw [hF1 t ht01, hF2 t ht01]
          simp only [show ¬ t ≤ c by linarith [hcβ_lt, ht.1], ↓reduceIte, show t ≤ β + s by linarith [ht.2, hv.2]]
          ring
        rw [hcongr]
        let H : ℝ → ℝ := fun x => -((β + s - x) ^ 2 / 2)
        have hd : ∀ x ∈ uIcc β v, HasDerivAt H ((β + s) - x) x := fun x _ => by
          have hg : HasDerivAt (fun t : ℝ => β + s - t) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub (β + s)
          have h1 : HasDerivAt (fun t : ℝ => -((β + s - t) ^ 2 / 2))
              (-(2 * (β + s - x) ^ 1 * (-1) / 2)) x := ((hg.pow 2).div_const 2).neg
          convert h1 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
        dsimp [H]; ring
      have hbase_β : (β - (r - ε)) * x₁ - (β - r) * x₂ = -(s ^ 2 / 2) := by
        have h1 : (β - (r - ε)) * x₁ - (β - r) * x₂ =
            ((c - (r - ε)) * x₁ - (c - r) * x₂) - (β - c) * δ := by dsimp [x₁]; ring
        rw [h1, show (c - (r - ε)) * x₁ - (c - r) * x₂ = 0 by linarith, zero_sub, hquad]
      linarith
    apply isSR_unifStepVisit
    · intro v hv
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      unfold apSigma
      rcases le_or_gt v (r - ε) with hvr1 | hr1v
      · rw [surplus_zero_of_le_r uniformM2N2 (apMech p') _ hv.1.le (by rw [apMech_r, hp'r]; exact hvr1),
            surplus_zero_of_le_r uniformM2N2 (apMech p) _ hv.1.le (by rw [apMech_r]; linarith), sub_self]
      · rw [surplus_apMech_in_pool uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
              (fun _ h => effDist_nonneg θ' 0 h) (hp'r ▸ hr1v.le) (hp'β ▸ hv.2.le.trans hcβ_lt.le), hx1_eq, hp'r]
        rcases le_or_gt v r with hvr | hrv
        · rw [surplus_zero_of_le_r uniformM2N2 (apMech p) _ hv.1.le (by rw [apMech_r]; exact hvr)]
          have h1 : 0 ≤ (v - (r - ε)) * x₁ := mul_nonneg (sub_nonneg.mpr hr1v.le) (by linarith [hx2_δ])
          linarith
        · rw [surplus_apMech_in_pool uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
                (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hrv.le (hv.2.le.trans hcβ_lt.le), hx2_eq]
          have h1 : (v - (r - ε)) * x₁ - (v - r) * x₂ =
              ((c - (r - ε)) * x₁ - (c - r) * x₂) + (c - v) * δ := by dsimp [x₁]; ring
          have h2 : 0 ≤ (c - v) * δ := mul_nonneg (sub_nonneg.mpr hv.2.le) hδ_pos.le
          linarith
    · intro v hv
      refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      rcases le_or_gt v β with hvβ | hβv
      · unfold apSigma
        rw [surplus_apMech_in_pool uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
              (fun _ h => effDist_nonneg θ' 0 h) (by rw [hp'r]; linarith [hv.1]) (hp'β ▸ hvβ),
            surplus_apMech_in_pool uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
              (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) (by linarith [hv.1]) hvβ,
            hx1_eq, hx2_eq, hp'r]
        have h1 : (v - (r - ε)) * x₁ - (v - r) * x₂ =
            ((c - (r - ε)) * x₁ - (c - r) * x₂) - (v - c) * δ := by dsimp [x₁]; ring
        have h2 : 0 ≤ (v - c) * δ := mul_nonneg (sub_nonneg.mpr hv.1.le) hδ_pos.le
        linarith
      · rw [hσ_above_β v ⟨hβv.le, hv.2.le⟩]; linarith [sq_nonneg (β + s - v)]
    · intro v hv
      have hσ_eq0 : apSigma uniformM2N2 p' p θ' v = 0 := by
        have hsub := apSigma_sub uniformM2N2 p' p θ' hβs_lt1.le hv.2.le
        have h0 := hσ_above_β (β + s) ⟨by linarith, le_rfl⟩
        rw [sub_self, zero_pow two_ne_zero, zero_div, neg_zero] at h0
        have hint0 : ∫ t in (β + s)..v, (alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
            alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t) = 0 := by
          have hc : ∀ t ∈ uIcc (β + s) v,
              alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
              alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t = 0 := by
            intro t ht; rw [uIcc_of_le hv.1.le] at ht
            have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [p.hβ0, ht.1], ht.2.trans hv.2.le⟩
            rw [alloc_apMech_ge_β uniformM2N2 p' _ (by change β ≤ t; linarith [ht.1]),
                alloc_apMech_ge_β uniformM2N2 p _ (by linarith [ht.1]),
                hF1 t ht01, hF2 t ht01]
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · simp only [show ¬ β + s ≤ c by linarith, le_rfl, ↓reduceIte]; ring
            · simp only [show ¬ t ≤ c by linarith, show ¬ t ≤ β + s by linarith, ↓reduceIte]; ring
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
        linarith
      exact ⟨fun _ => hσ_eq0.ge, fun _ => hσ_eq0.le⟩
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
  refine ⟨p', θ', hSR', ?_⟩
  rw [unif_apRev_symm, sellerRev_apMech]
  unfold apRevFormula
  have hGr1 : effDist uniformM2N2 θ' 0 p'.r = (1 + r - 2 * ε - s - 2 * (u - s)) / 2 := by
    change effDist uniformM2N2 θ' 0 (r - ε) = _
    rw [hF1 (r - ε) ⟨hr1_0, hr1_β.trans p.hβ1⟩]
    simp only [show r - ε ≤ c by linarith, ↓reduceIte]
    dsimp [c]; ring
  have hGβ1 : effDist uniformM2N2 θ' 0 p'.β = (1 + β + s) / 2 := by
    change effDist uniformM2N2 θ' 0 β = _
    rw [hF1 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show ¬ β ≤ c by linarith, show β ≤ β + s by linarith, ↓reduceIte]
  have hint_top : ∫ v in p'.β..1,
        ((uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
          ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) =
      s * (2 * ((1 + β + s) / 2) - ((1 + β + s) / 2) ^ 2) +
      ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)) := by
    change ∫ v in β..1, _ = _
    have hi_a : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume β (β + s) :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc β (β + s)) => hv.2.trans hβs_lt1.le)).intervalIntegrable_of_Icc (by linarith)
    have hi_b : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume (β + s) 1 :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc (β + s) 1) => hv.2)).intervalIntegrable_of_Icc hβs_lt1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b, ← unif_integral_symm_top (β + s)]
    congr 1
    · have hc : ∀ v ∈ uIcc β (β + s),
          (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
            ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n =
          2 * ((1 + β + s) / 2) - ((1 + β + s) / 2) ^ 2 := by
        intro v hv; rw [uIcc_of_le (by linarith : β ≤ β + s)] at hv
        rw [hF1 v ⟨p.hβ0.trans hv.1, hv.2.trans hβs_lt1.le⟩]
        simp only [show ¬ v ≤ c by linarith [hcβ_lt, hv.1], hv.2, ↓reduceIte]
        change (2 : ℝ) * ((1 + β + s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + β + s) / 2) ^ 2 = _
        ring
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    · apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hβs_lt1.le] at hv; dsimp only
      rw [hF1 v ⟨by linarith [p.hβ0, hv.1], hv.2⟩]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp only [show ¬ β + s ≤ c by linarith, le_rfl, ↓reduceIte]
        change (2 : ℝ) * ((1 + β + s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + β + s) / 2) ^ 2 = _
        ring
      · simp only [show ¬ v ≤ c by linarith, show ¬ v ≤ β + s by linarith, ↓reduceIte]
        change (2 : ℝ) * ((1 + v) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + v) / 2) ^ 2 = _
        ring
  rw [hGr1, hGβ1, hpool]
  dsimp only
  rw [hint_top]
  have hdiff_eq : ((2 : ℝ) * (r - ε) * (((1 + r - 2 * ε - s - 2 * (u - s)) / 2 + (1 + β + s) / 2) / 2) *
          ((1 + β + s) / 2 - (1 + r - 2 * ε - s - 2 * (u - s)) / 2) -
        (2 : ℝ) * (β - (r - ε)) * (((1 + r - 2 * ε - s - 2 * (u - s)) / 2 + (1 + β + s) / 2) / 2) *
          (1 - (1 + β + s) / 2) + 1 - β * ((1 + β + s) / 2) ^ 2 -
        (s * (2 * ((1 + β + s) / 2) - ((1 + β + s) / 2) ^ 2) +
        ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)))) -
      unifR0 r β = s * Q2Poly r β s ((u - s) / s) (ε / s) := by
    unfold Q2Poly unifR0; field_simp [hs0.ne']; ring
  have hprod_pos : 0 < s * Q2Poly r β s ((u - s) / s) (ε / s) := mul_pos hs0 hQ2_pos
  have hn_eq : (uniformM2N2.n : ℝ) = 2 := by norm_num [uniformM2N2]
  have hpow2 : ∀ t : ℝ, t ^ uniformM2N2.n = t ^ 2 := fun _ => rfl
  rw [hp'r, hp'β, hn_eq, hpow2]
  linarith [hdiff_eq]

private noncomputable def Q3Poly (r β δ s : ℝ) : ℝ :=
  (β - r) * (1 - 2 * r) / 8 + (1 / 4 - β + r / 2) * s + (1 / 8 - 3 / 4 * β + r / 2) * δ +
    (3 / 4) * s * δ + (7 / 12) * δ ^ 2

private lemma pure_ap_fail_B3_exists_params (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r = 0) :
    ∃ δ s : ℝ,
      0 < δ ∧ δ < (p.β - p.r) / 8 ∧ 0 < s ∧ s < (p.β - p.r) / 4 ∧ p.β + s < 1 ∧
      s ^ 2 + δ * s = δ * (p.β - p.r - δ) / 2 ∧
      0 < Q3Poly p.r p.β δ s := by
  set r := p.r
  set β := p.β
  have hr_lt_half : r < 1 / 2 := by
    by_contra hge; push Not at hge
    have h1 : (β - r) ^ 2 < (1 - 1 / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (β - r)]
  let sf : ℝ → ℝ := fun δ => (-δ + Real.sqrt (2 * δ * (β - r) - δ ^ 2)) / 2
  have hsf_lim : Tendsto sf (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => (-δ + Real.sqrt (2 * δ * (β - r) - δ ^ 2)) / 2) := by
      fun_prop
    simpa [sf] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ3_lim : Tendsto (fun δ => Q3Poly r β δ (sf δ)) (𝓝[>] 0) (𝓝 ((β - r) * (1 - 2 * r) / 8)) := by
    have hcont : Continuous (fun q : ℝ × ℝ => Q3Poly r β q.1 q.2) := by unfold Q3Poly; fun_prop
    have h := tendsto_comp_prod₂ hcont (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hsf_lim
    have hval : Q3Poly r β 0 0 = (β - r) * (1 - 2 * r) / 8 := by unfold Q3Poly; ring
    rwa [hval] at h
  have hslope_pos : 0 < (β - r) * (1 - 2 * r) / 8 := by nlinarith
  have hev_Q3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < Q3Poly r β δ (sf δ) := hQ3_lim.eventually (Ioi_mem_nhds hslope_pos)
  have hev_s_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), sf δ < min ((β - r) / 4) (1 - β) :=
    hsf_lim.eventually (Iio_mem_nhds (lt_min (by linarith) (sub_pos.mpr hβ1)))
  have hev_δ_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (β - r) / 8 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds (by linarith))
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hall := (hev_pos.and hev_Q3).and (hev_s_small.and hev_δ_small)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨δ, ⟨⟨hδ_pos, hQ3_pos⟩, hs_small, hδ_small⟩⟩ := hall.exists
  have hrad_pos : 0 < 2 * δ * (β - r) - δ ^ 2 := by nlinarith
  have hs_pos : 0 < sf δ := by
    dsimp [sf]
    have hlt : δ < Real.sqrt (2 * δ * (β - r) - δ ^ 2) := calc
      δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_pos.le).symm
      _ < Real.sqrt (2 * δ * (β - r) - δ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith)
    linarith
  have hs_quad : sf δ ^ 2 + δ * sf δ = δ * (β - r - δ) / 2 := by
    dsimp only [sf]
    have hsq : Real.sqrt (2 * δ * (β - r) - δ ^ 2) ^ 2 = 2 * δ * (β - r) - δ ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    nlinarith [hsq]
  have hs_β1 : β + sf δ < 1 := by linarith [lt_of_lt_of_le hs_small (min_le_right _ _)]
  have hs_br4 : sf δ < (β - r) / 4 := lt_of_lt_of_le hs_small (min_le_left _ _)
  exact ⟨δ, sf δ, hδ_pos, hδ_small, hs_pos, hs_br4, hs_β1, hs_quad, hQ3_pos⟩

/-- Case B3 of Theorem S4.1: `0 ≤ r < β < 1` with `C(r, β) = 0`
(shrink pool top `r₁ = r`, `β₁ = β - δ`, earning `((β - r)(1 - 2r)/8)*δ + O(δ^{3/2}) > 0`). -/
private lemma pure_ap_fail_interior_C_zero (p : APParam) (hrβ : p.r < p.β) (hβ1 : p.β < 1)
    (hC : p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r = 0) :
    ∃ (p' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' ∧
      apRev uniformM2N2 rfl p p < sellerRev uniformM2N2 (apMech p') θ' 0 := by
  set r := p.r
  set β := p.β
  obtain ⟨δ, s, hδ_pos, hδ_small, hs_pos, hs_br4, hs_β1, hs_quad, hQ3_pos⟩ :=
    pure_ap_fail_B3_exists_params p hrβ hβ1 hC
  change β + s < 1 at hs_β1
  change s ^ 2 + δ * s = δ * (β - r - δ) / 2 at hs_quad
  set m₁ := (β - r) / 2 - 3 / 2 * δ - s
  have hm1_pos : 0 < m₁ := by dsimp [m₁]; linarith
  have hcm_lt : r + m₁ < β - δ := by dsimp [m₁]; linarith
  have hr_lt_b1 : r < β - δ := by linarith
  let p' : APParam := APParam.mk r (β - δ) p.hr0 hr_lt_b1.le (by linarith [p.hβ1])
  let θ' := unifStepVisit (r + m₁) (β - δ) (β + s) 1 0 1 (1 / 2)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  have hF1 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' 0 v =
      if v ≤ r + m₁ then (1 + 2 * v - 2 * (r + m₁) + β - 2 * δ - s) / 2
      else if v ≤ β - δ then (1 + β - 2 * δ - s) / 2
      else if v ≤ β + s then (1 + 2 * v - β - s) / 2
      else (1 + v) / 2 := by
    intro v hv
    rw [effDist_unifStepVisit_zero (r + m₁) (β - δ) (β + s) 1 0 1 (1 / 2)
        (by linarith [p.hr0]) hcm_lt.le (by linarith) hs_β1.le _ _ _ _ hv]
    split_ifs with h1 h2 h3
    · rw [max_eq_right h1, max_eq_right (h1.trans hcm_lt.le), max_eq_right (h1.trans (by linarith))]; ring
    · push Not at h1
      rw [max_eq_left h1.le, max_eq_right h2, max_eq_right (h2.trans (by linarith))]; ring
    · push Not at h1 h2
      rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_right h3]; ring
    · push Not at h1 h2 h3
      rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_left h3.le]; ring
  have hF2 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) v =
      if v ≤ r + m₁ then (1 + 2 * (r + m₁) - β + 2 * δ + s) / 2
      else if v ≤ β - δ then (1 + 2 * v - β + 2 * δ + s) / 2
      else if v ≤ β + s then (1 + β + s) / 2
      else (1 + v) / 2 := by
    intro v hv
    have hsum := duopoly_effDist_sum uniformM2N2 rfl θ' hv.2
    rw [uniformM2N2_F_eq hv.1, hF1 v hv] at hsum
    split_ifs at hsum ⊢ <;> linarith
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]; simp [Finset.sum_range_succ]; ring
  set xbar := (2 + r + β - δ) / 4
  have hp'r : p'.r = r := rfl
  have hp'β : p'.β = β - δ := rfl
  have hx1_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' 0 p'.r) (effDist uniformM2N2 θ' 0 p'.β) = xbar := by
    rw [hpool, hp'r, hp'β, hF1 r ⟨p.hr0, p.hr1⟩, hF1 (β - δ) ⟨by linarith [p.hr0], by linarith [p.hβ1]⟩]
    simp only [show r ≤ r + m₁ by linarith, ↓reduceIte, show ¬ β - δ ≤ r + m₁ by linarith, le_refl]
    dsimp [xbar, m₁]; ring
  have hx2_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.r)
      (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) p.β) = xbar := by
    rw [hpool, hF2 r ⟨p.hr0, p.hr1⟩, hF2 β ⟨p.hβ0, p.hβ1⟩]
    simp only [show r ≤ r + m₁ by linarith, ↓reduceIte, show ¬ β ≤ r + m₁ by linarith,
      show ¬ β ≤ β - δ by linarith, show β ≤ β + s by linarith]
    dsimp [xbar, m₁]; ring
  have hSR' : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' := by
    have hσ_below : ∀ v ∈ Icc (0 : ℝ) (β - δ), apSigma uniformM2N2 p' p θ' v = 0 := by
      intro v hv
      unfold apSigma
      rcases le_or_gt v r with hvr | hrv
      · rw [surplus_zero_of_le_r uniformM2N2 (apMech p') _ hv.1 (by rw [apMech_r, hp'r]; exact hvr),
            surplus_zero_of_le_r uniformM2N2 (apMech p) _ hv.1 (by rw [apMech_r]; exact hvr), sub_self]
      · rw [surplus_apMech_in_pool uniformM2N2 p' _ (vs_effDist_monotoneOn θ' 0)
              (fun _ h => effDist_nonneg θ' 0 h) (hp'r ▸ hrv.le) (hp'β ▸ hv.2),
            surplus_apMech_in_pool uniformM2N2 p _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
              (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hrv.le (hv.2.trans (by linarith)),
            hx1_eq, hx2_eq, hp'r]; ring
    have hσ_mid1 : ∀ v ∈ Icc (β - δ) β,
        apSigma uniformM2N2 p' p θ' v = (v - (β - δ)) * (m₁ / 2 + (v - (β - δ)) / 2) := by
      intro v hv
      have hsub := apSigma_sub uniformM2N2 p' p θ' (u := β - δ) (v := v) (by linarith [p.hβ1]) (hv.2.trans p.hβ1)
      rw [hσ_below (β - δ) ⟨by linarith [p.hr0], le_rfl⟩, sub_zero] at hsub
      rw [hsub]
      have hcongr : ∫ t in (β - δ)..v, (alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
            alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t) =
          ∫ t in (β - δ)..v, (m₁ / 2 + (t - (β - δ))) := by
        rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1]
        apply MeasureTheory.integral_congr_ae
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ v := ae_iff.mpr (by simp)
        change ∀ᵐ t ∂(volume.restrict (Ioc (β - δ) v)),
          alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
          alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t =
            m₁ / 2 + (t - (β - δ))
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with t htv hmem
        have ht_lt_β : t < β := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 htv) hv.2
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [p.hr0, hmem.1], ht_lt_β.le.trans p.hβ1⟩
        rw [alloc_apMech_ge_β uniformM2N2 p' _ hmem.1.le,
            alloc_apMech_in_pool uniformM2N2 p _ (lt_trans hr_lt_b1 hmem.1) ht_lt_β, hx2_eq,
            hF1 t ht01]
        simp only [show ¬ t ≤ r + m₁ by linarith [hcm_lt, hmem.1], show ¬ t ≤ β - δ by linarith [hmem.1],
          show t ≤ β + s by linarith [ht_lt_β], ↓reduceIte]
        change ((1 + 2 * t - β - s) / 2) ^ 1 - xbar = m₁ / 2 + (t - (β - δ))
        dsimp [xbar, m₁]; ring
      rw [hcongr]
      let H : ℝ → ℝ := fun x => (x - (β - δ)) * (m₁ / 2 + (x - (β - δ)) / 2)
      have hd : ∀ x ∈ uIcc (β - δ) v, HasDerivAt H (m₁ / 2 + (x - (β - δ))) x := fun x _ => by
        have hg := (hasDerivAt_id x).sub_const (β - δ)
        have h1 : HasDerivAt (fun t : ℝ => (t - (β - δ)) * (m₁ / 2)) (1 * (m₁ / 2)) x := hg.mul_const (m₁ / 2)
        have h2 : HasDerivAt (fun t : ℝ => (t - (β - δ)) ^ 2 / 2) (2 * (x - (β - δ)) ^ 1 * 1 / 2) x :=
          (hg.pow 2).div_const 2
        have hEq : H = fun t => (t - (β - δ)) * (m₁ / 2) + (t - (β - δ)) ^ 2 / 2 := by
          ext t; dsimp [H]; ring
        rw [hEq]; convert h1.add h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      dsimp [H]; ring
    have hσ_mid2 : ∀ v ∈ Icc β (β + s), apSigma uniformM2N2 p' p θ' v = (β + s - v) ^ 2 / 2 := by
      intro v hv
      have hsub := apSigma_sub uniformM2N2 p' p θ' p.hβ1 (hv.2.trans hs_β1.le)
      have hβ_val := hσ_mid1 β ⟨by linarith, le_rfl⟩
      have hβ_eq : apSigma uniformM2N2 p' p θ' β = s ^ 2 / 2 := by
        rw [hβ_val]; dsimp [m₁]; linarith [hs_quad]
      have hcongr : ∫ t in β..v, (alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
            alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t) =
          ∫ t in β..v, (t - (β + s)) := by
        apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hv.1] at ht; dsimp only
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨p.hβ0.trans ht.1, ht.2.trans (hv.2.trans hs_β1.le)⟩
        rw [alloc_apMech_ge_β uniformM2N2 p' _ (by change β - δ ≤ t; linarith [ht.1]),
            alloc_apMech_ge_β uniformM2N2 p _ ht.1, hF1 t ht01, hF2 t ht01]
        simp only [show ¬ t ≤ r + m₁ by linarith [ht.1], show ¬ t ≤ β - δ by linarith [ht.1],
          ht.2.trans hv.2, ↓reduceIte]
        change ((1 + 2 * t - β - s) / 2) ^ 1 - ((1 + β + s) / 2) ^ 1 = t - (β + s)
        ring
      rw [hcongr] at hsub
      let H : ℝ → ℝ := fun x => (x - (β + s)) ^ 2 / 2
      have hd : ∀ x ∈ uIcc β v, HasDerivAt H (x - (β + s)) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => (t - (β + s)) ^ 2 / 2)
            (2 * (x - (β + s)) ^ 1 * 1 / 2) x :=
          (((hasDerivAt_id x).sub_const (β + s)).pow 2).div_const 2
        convert h1 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)] at hsub
      dsimp [H] at hsub; linarith
    apply isSR_unifStepVisit
    · intro v hv
      have h0 := hσ_below v ⟨hv.1.le, hv.2.le.trans hcm_lt.le⟩
      exact ⟨fun _ => h0.ge, fun h => absurd h (lt_irrefl 1)⟩
    · intro v hv
      have h0 := hσ_below v ⟨by linarith [p.hr0, hv.1], hv.2.le⟩
      exact ⟨fun h => absurd h (lt_irrefl 0), fun _ => h0.le⟩
    · intro v hv
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      rcases le_or_gt v β with hvβ | hβv
      · rw [hσ_mid1 v ⟨hv.1.le, hvβ⟩]
        exact mul_nonneg (sub_nonneg.mpr hv.1.le) (by linarith [hv.1])
      · rw [hσ_mid2 v ⟨hβv.le, hv.2.le⟩]; positivity
    · intro v hv
      have hσ_eq0 : apSigma uniformM2N2 p' p θ' v = 0 := by
        have hsub := apSigma_sub uniformM2N2 p' p θ' hs_β1.le hv.2.le
        have h0 := hσ_mid2 (β + s) ⟨by linarith, le_rfl⟩
        rw [sub_self, zero_pow two_ne_zero, zero_div] at h0
        have hint0 : ∫ t in (β + s)..v, (alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
            alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t) = 0 := by
          have hc : ∀ t ∈ uIcc (β + s) v,
              alloc uniformM2N2 (apMech p') (effDist uniformM2N2 θ' 0) t -
              alloc uniformM2N2 (apMech p) (effDist uniformM2N2 θ' (rivalIdx uniformM2N2)) t = 0 := by
            intro t ht; rw [uIcc_of_le hv.1.le] at ht
            have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [p.hβ0, ht.1], ht.2.trans hv.2.le⟩
            rw [alloc_apMech_ge_β uniformM2N2 p' _ (by change β - δ ≤ t; linarith [ht.1]),
                alloc_apMech_ge_β uniformM2N2 p _ (by linarith [ht.1]), hF1 t ht01, hF2 t ht01]
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · simp only [show ¬ β + s ≤ r + m₁ by linarith, show ¬ β + s ≤ β - δ by linarith, le_rfl, ↓reduceIte]; ring
            · simp only [show ¬ t ≤ r + m₁ by linarith, show ¬ t ≤ β - δ by linarith, show ¬ t ≤ β + s by linarith, ↓reduceIte]; ring
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
        linarith
      exact ⟨fun _ => hσ_eq0.ge, fun _ => hσ_eq0.le⟩
  refine ⟨p', θ', hSR', ?_⟩
  rw [unif_apRev_symm, sellerRev_apMech]
  unfold apRevFormula
  have hGr1 : effDist uniformM2N2 θ' 0 p'.r = (1 + r + δ + s) / 2 := by
    change effDist uniformM2N2 θ' 0 r = _
    rw [hF1 r ⟨p.hr0, p.hr1⟩]
    simp only [show r ≤ r + m₁ by linarith, ↓reduceIte]; dsimp [m₁]; ring
  have hGβ1 : effDist uniformM2N2 θ' 0 p'.β = (1 + β - 2 * δ - s) / 2 := by
    change effDist uniformM2N2 θ' 0 (β - δ) = _
    rw [hF1 (β - δ) ⟨by linarith [p.hr0], by linarith [p.hβ1]⟩]
    simp only [show ¬ β - δ ≤ r + m₁ by linarith, le_rfl, ↓reduceIte]
  have hint_top : ∫ v in p'.β..1,
        ((uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
          ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) =
      ((((1 + β - 2 * δ - s) / 2 + (β + s) - (β - δ)) ^ 2 -
          ((1 + β - 2 * δ - s) / 2 + (β + s) - (β - δ)) ^ 3 / 3) -
        (((1 + β - 2 * δ - s) / 2) ^ 2 - ((1 + β - 2 * δ - s) / 2) ^ 3 / 3)) +
      ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)) := by
    change ∫ v in (β - δ)..1, _ = _
    have hi_a : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume (β - δ) (β + s) :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc (β - δ) (β + s)) => hv.2.trans hs_β1.le)).intervalIntegrable_of_Icc (by linarith)
    have hi_b : IntervalIntegrable (fun v => (uniformM2N2.n : ℝ) * (effDist uniformM2N2 θ' 0 v) ^ (uniformM2N2.n - 1) -
        ((uniformM2N2.n : ℝ) - 1) * (effDist uniformM2N2 θ' 0 v) ^ uniformM2N2.n) volume (β + s) 1 :=
      (((continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _)).sub
        (continuousOn_const.mul ((effDist_continuousOn θ' 0).pow _))).mono
          (fun _ (hv : _ ∈ Icc (β + s) 1) => hv.2)).intervalIntegrable_of_Icc hs_β1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
        ← unif_integral_full_top (β - δ) (β + s) ((1 + β - 2 * δ - s) / 2), ← unif_integral_symm_top (β + s)]
    congr 1
    · apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le (by linarith : β - δ ≤ β + s)] at hv; dsimp only
      rw [hF1 v ⟨by linarith [p.hr0, hv.1], hv.2.trans hs_β1.le⟩]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp only [show ¬ β - δ ≤ r + m₁ by linarith, le_rfl, ↓reduceIte]
        change (2 : ℝ) * ((1 + β - 2 * δ - s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + β - 2 * δ - s) / 2) ^ 2 = _
        ring
      · simp only [show ¬ v ≤ r + m₁ by linarith, show ¬ v ≤ β - δ by linarith, hv.2, ↓reduceIte]
        change (2 : ℝ) * ((1 + 2 * v - β - s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + 2 * v - β - s) / 2) ^ 2 = _
        ring
    · apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hs_β1.le] at hv; dsimp only
      rw [hF1 v ⟨by linarith [p.hβ0, hv.1], hv.2⟩]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp only [show ¬ β + s ≤ r + m₁ by linarith, show ¬ β + s ≤ β - δ by linarith, le_rfl, ↓reduceIte]
        change (2 : ℝ) * ((1 + 2 * (β + s) - β - s) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + 2 * (β + s) - β - s) / 2) ^ 2 = _
        ring
      · simp only [show ¬ v ≤ r + m₁ by linarith, show ¬ v ≤ β - δ by linarith, show ¬ v ≤ β + s by linarith, ↓reduceIte]
        change (2 : ℝ) * ((1 + v) / 2) ^ 1 - ((2 : ℝ) - 1) * ((1 + v) / 2) ^ 2 = _
        ring
  rw [hGr1, hGβ1, hpool]
  dsimp only
  rw [hint_top, hp'r, hp'β]
  have hdiff_eq : ((2 : ℝ) * r * (((1 + r + δ + s) / 2 + (1 + β - 2 * δ - s) / 2) / 2) *
          ((1 + β - 2 * δ - s) / 2 - (1 + r + δ + s) / 2) -
        (2 : ℝ) * ((β - δ) - r) * (((1 + r + δ + s) / 2 + (1 + β - 2 * δ - s) / 2) / 2) *
          (1 - (1 + β - 2 * δ - s) / 2) + 1 - (β - δ) * ((1 + β - 2 * δ - s) / 2) ^ 2 -
        (((((1 + β - 2 * δ - s) / 2 + (β + s) - (β - δ)) ^ 2 -
            ((1 + β - 2 * δ - s) / 2 + (β + s) - (β - δ)) ^ 3 / 3) -
          (((1 + β - 2 * δ - s) / 2) ^ 2 - ((1 + β - 2 * δ - s) / 2) ^ 3 / 3)) +
        ((11 / 12 : ℝ) - (3 / 4 * (β + s) + 1 / 4 * (β + s) ^ 2 - 1 / 12 * (β + s) ^ 3)))) -
      unifR0 r β = δ * Q3Poly r β δ s := by
    have hq1 : s ^ 2 + δ * s - δ * (β - r - δ) / 2 = 0 := by linarith [hs_quad]
    unfold Q3Poly unifR0
    linear_combination (1 / 4 * s + 1 / 4 * δ) * hC + (1 / 4 + 1 / 2 * δ - 1 / 2 * β) * hq1
  have hprod_pos : 0 < δ * Q3Poly r β δ s := mul_pos hδ_pos hQ3_pos
  have hn_eq : (uniformM2N2.n : ℝ) = 2 := by norm_num [uniformM2N2]
  have hpow2 : ∀ t : ℝ, t ^ uniformM2N2.n = t ^ 2 := fun _ => rfl
  rw [hn_eq, hpow2]
  linarith [hdiff_eq]

/-- Subcase C1 of Theorem S4.1: Pure posted price `β = 1`, `0 ≤ p < √5 - 2` (`1 - 4p - p² > 0`). -/
private lemma pure_ap_fail_posted_C1 (q : APParam) (hβ : q.β = 1) (hp1 : q.r < 1)
    (hlow : 0 < 1 - 4 * q.r - q.r ^ 2) :
    ∃ (q' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q' q) θ' ∧
      apRev uniformM2N2 rfl q q < sellerRev uniformM2N2 (apMech q') θ' 0 := by
  set p := q.r
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]; simp [Finset.sum_range_succ]; ring
  let Q : ℝ → ℝ := fun t => (1 - 4 * p - p ^ 2) / 2 - p * t - 2 * t ^ 2
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 ((1 - 4 * p - p ^ 2) / 2)) := by
    have hc : Continuous Q := by dsimp [Q]; fun_prop
    simpa [Q] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_Q : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Q t := hQ_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 - p) / 4 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds (by linarith))
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ⟨ht0, hQt⟩, ht_lt⟩ := ((hev_pos.and hev_Q).and hev_t).exists
  set c := (1 + p) / 2 + t
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  have hp_lt_c : p < c := by dsimp [c]; linarith
  set x₁ := (1 + c) / 2
  set x₂ := (2 + p - c) / 2
  have hx1_pos : 0 < x₁ := by dsimp [x₁, c]; linarith [q.hr0]
  have hx2_pos : 0 < x₂ := by dsimp [x₂, c]; linarith [q.hr0]
  set ε := 2 * t * (c - p) / (1 + c)
  have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) (sub_pos.mpr hp_lt_c)) (by linarith [q.hr0])
  have hε_lt : ε < c - p := by
    dsimp [ε]
    rw [div_lt_iff₀ (by linarith [q.hr0] : 0 < 1 + c)]
    have : 2 * t < 1 + c := by dsimp [c]; linarith [q.hr0]
    nlinarith [sub_pos.mpr hp_lt_c]
  let q' : APParam := APParam.mk (p + ε) 1 (by linarith [q.hr0]) (by linarith) le_rfl
  let θ' := unifStepVisit c 1 1 0 1 1 1
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  have hF1 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' 0 v = if v ≤ c then c else v := by
    intro v hv
    rw [effDist_unifStepVisit_zero c 1 1 0 1 1 1 (by linarith [q.hr0]) hc_lt1.le le_rfl le_rfl _ _ _ _ hv]
    split_ifs with h1
    · rw [max_eq_right h1, max_eq_right hv.2]; ring
    · push Not at h1; rw [max_eq_left h1.le, max_eq_right hv.2]; ring
  have hF2 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) v =
      if v ≤ c then 1 + v - c else 1 := by
    intro v hv
    have hsum := duopoly_effDist_sum uniformM2N2 rfl θ' hv.2
    rw [uniformM2N2_F_eq hv.1, hF1 v hv] at hsum
    split_ifs at hsum ⊢ <;> linarith
  have hx1_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' 0 q'.r) (effDist uniformM2N2 θ' 0 q'.β) = x₁ := by
    rw [hpool]
    change (effDist uniformM2N2 θ' 0 (p + ε) + effDist uniformM2N2 θ' 0 1) / 2 = x₁
    rw [hF1 (p + ε) ⟨by linarith [q.hr0], by linarith⟩, hF1 1 ⟨zero_le_one, le_rfl⟩]
    simp only [show p + ε ≤ c by linarith, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
    dsimp [x₁]; ring
  have hx2_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) q.r)
      (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) q.β) = x₂ := by
    rw [hpool, hβ, hF2 p ⟨q.hr0, q.hr1⟩, hF2 1 ⟨zero_le_one, le_rfl⟩]
    simp only [hp_lt_c.le, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
    dsimp [x₂]; ring
  have hx_diff : x₁ - x₂ = t := by dsimp [x₁, x₂, c]; ring
  have hindiff : (c - (p + ε)) * x₁ = (c - p) * x₂ := by
    dsimp only [ε, x₁]
    have h1 : (2 * t * (c - p) / (1 + c)) * ((1 + c) / 2) = t * (c - p) := by
      have hne : (1 + c) ≠ 0 := by linarith [q.hr0]
      field_simp [hne]
    have h2 : (c - (p + 2 * t * (c - p) / (1 + c))) * ((1 + c) / 2) =
        (c - p) * ((1 + c) / 2) - (2 * t * (c - p) / (1 + c)) * ((1 + c) / 2) := by ring
    rw [h2, h1]; dsimp [x₂, c]; ring
  have hSR' : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q' q) θ' := by
    apply isSR_unifStepVisit
    · intro v hv
      refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      unfold apSigma
      rcases le_or_gt v p with hvp | hpv
      · rw [surplus_zero_of_le_r uniformM2N2 (apMech q') _ hv.1.le (by rw [apMech_r]; change v ≤ p + ε; linarith),
            surplus_zero_of_le_r uniformM2N2 (apMech q) _ hv.1.le (by rw [apMech_r]; exact hvp), sub_self]
      · rw [surplus_apMech_in_pool uniformM2N2 q _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
              (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hpv.le (by rw [hβ]; exact hv.2.le.trans hc_lt1.le), hx2_eq]
        rcases le_or_gt v (p + ε) with hvp1 | hp1v
        · rw [surplus_zero_of_le_r uniformM2N2 (apMech q') _ hv.1.le (by rw [apMech_r]; exact hvp1)]
          nlinarith [sub_pos.mpr hpv]
        · rw [surplus_apMech_in_pool uniformM2N2 q' _ (vs_effDist_monotoneOn θ' 0)
                (fun _ h => effDist_nonneg θ' 0 h) hp1v.le (hv.2.le.trans hc_lt1.le), hx1_eq]
          change (v - (p + ε)) * x₁ - (v - p) * x₂ ≤ 0
          have h1 : (v - (p + ε)) * x₁ - (v - p) * x₂ =
              ((c - (p + ε)) * x₁ - (c - p) * x₂) - (c - v) * (x₁ - x₂) := by ring
          rw [h1]; nlinarith [sub_pos.mpr hv.2]
    · intro v hv
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      unfold apSigma
      rw [surplus_apMech_in_pool uniformM2N2 q' _ (vs_effDist_monotoneOn θ' 0)
            (fun _ h => effDist_nonneg θ' 0 h) (by change p + ε ≤ v; linarith [hv.1]) hv.2.le,
          surplus_apMech_in_pool uniformM2N2 q _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
            (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) (by linarith [hv.1]) (by rw [hβ]; exact hv.2.le),
          hx1_eq, hx2_eq]
      change 0 ≤ (v - (p + ε)) * x₁ - (v - p) * x₂
      have h1 : (v - (p + ε)) * x₁ - (v - p) * x₂ =
          ((c - (p + ε)) * x₁ - (c - p) * x₂) + (v - c) * (x₁ - x₂) := by ring
      rw [h1]; nlinarith [sub_pos.mpr hv.1]
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
  refine ⟨q', θ', hSR', ?_⟩
  have hq'r : q'.r = p + ε := rfl
  have hq'β : q'.β = 1 := rfl
  rw [unif_apRev_symm, hβ, sellerRev_apMech]
  unfold apRevFormula
  dsimp only
  rw [hq'r, hq'β, hF1 (p + ε) ⟨by linarith [q.hr0], by linarith⟩, hF1 1 ⟨zero_le_one, le_rfl⟩]
  simp only [show p + ε ≤ c by linarith, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
  rw [hpool, intervalIntegral.integral_same]
  have hn_eq : (uniformM2N2.n : ℝ) = 2 := by norm_num [uniformM2N2]
  have hpow2 : ∀ t : ℝ, t ^ uniformM2N2.n = t ^ 2 := fun _ => rfl
  rw [hn_eq, hpow2]
  have hdiff : ((2 : ℝ) * (p + ε) * ((c + 1) / 2) * (1 - c) -
      (2 : ℝ) * (1 - (p + ε)) * ((c + 1) / 2) * (1 - 1) + 1 - 1 * 1 ^ 2 - 0) - unifR0 p 1 = t * Q t := by
    have hne : 1 + c ≠ 0 := by linarith [q.hr0]
    dsimp only [ε, Q, unifR0]
    have h1 : (p + 2 * t * (c - p) / (1 + c)) * (c + 1) = p * (c + 1) + 2 * t * (c - p) := by
      field_simp [hne]; ring
    calc (2 : ℝ) * (p + 2 * t * (c - p) / (1 + c)) * ((c + 1) / 2) * (1 - c) -
          (2 : ℝ) * (1 - (p + 2 * t * (c - p) / (1 + c))) * ((c + 1) / 2) * (1 - 1) + 1 - 1 * 1 ^ 2 - 0 -
          (1 + 6 * p - 3 * p ^ 2 - 3 * p ^ 3 - 3 * 1 * p ^ 2 + 3 * 1 ^ 2 * p - 1 ^ 3) / 12
        = ((p + 2 * t * (c - p) / (1 + c)) * (c + 1)) * (1 - c) -
          (1 + 6 * p - 3 * p ^ 2 - 3 * p ^ 3 - 3 * 1 * p ^ 2 + 3 * 1 ^ 2 * p - 1 ^ 3) / 12 := by ring
      _ = (p * (c + 1) + 2 * t * (c - p)) * (1 - c) -
          (1 + 6 * p - 3 * p ^ 2 - 3 * p ^ 3 - 3 * 1 * p ^ 2 + 3 * 1 ^ 2 * p - 1 ^ 3) / 12 := by rw [h1]
      _ = t * ((1 - 4 * p - p ^ 2) / 2 - p * t - 2 * t ^ 2) := by dsimp [c]; ring
  have hprod_pos : 0 < t * Q t := mul_pos ht0 hQt
  linarith [hdiff]

/-- Subcase C2 of Theorem S4.1: Pure posted price `β = 1`, `√5 - 2 ≤ p < 1` (`1 - 4p - p² ≤ 0`). -/
private lemma pure_ap_fail_posted_C2 (q : APParam) (hβ : q.β = 1) (hp1 : q.r < 1)
    (hhigh : 1 - 4 * q.r - q.r ^ 2 ≤ 0) :
    ∃ (q' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q' q) θ' ∧
      apRev uniformM2N2 rfl q q < sellerRev uniformM2N2 (apMech q') θ' 0 := by
  set p := q.r
  have hpool : ∀ x y : ℝ, poolAvg uniformM2N2.n x y = (x + y) / 2 := fun x y => by
    change poolAvg 2 x y = (x + y) / 2
    rw [poolAvg_eq_sum 2 (by decide)]; simp [Finset.sum_range_succ]; ring
  have hp_pos : 0 < p := by nlinarith [q.hr0]
  have hnum_pos : 0 < -p ^ 3 + 7 * p ^ 2 + 13 * p - 3 := by
    have hid : -p ^ 3 + 7 * p ^ 2 + 13 * p - 3 = 3 * (4 * p + p ^ 2 - 1) + p * (1 + 4 * p - p ^ 2) := by ring
    rw [hid]; nlinarith [q.hr1]
  let zf : ℝ → ℝ := fun ε => (-(1 - p + 2 * ε) + Real.sqrt ((1 - p + 2 * ε) ^ 2 + 8 * ((1 + p) * ε - ε ^ 2))) / 4
  have hzf_lim : Tendsto zf (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous zf := by dsimp [zf]; fun_prop
    have h0 : zf 0 = 0 := by
      dsimp [zf]; simp [Real.sqrt_sq (sub_nonneg.mpr hp1.le)]
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hid0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hzf_div_lim : Tendsto (fun ε => zf ε / ε) (𝓝[>] 0) (𝓝 ((1 + p) / (1 - p))) := by
    have hden_lim : Tendsto (fun ε : ℝ => 1 - p + 2 * ε + 2 * zf ε) (𝓝[>] 0) (𝓝 (1 - p)) := by
      simpa using (((tendsto_const_nhds (x := 1 - p)).add (hid0.const_mul 2)).add
        (hzf_lim.const_mul 2))
    have hlim2 : Tendsto (fun ε : ℝ => (1 + p - ε) / (1 - p + 2 * ε + 2 * zf ε)) (𝓝[>] 0)
        (𝓝 ((1 + p) / (1 - p))) := by
      have hnum : Tendsto (fun ε : ℝ => 1 + p - ε) (𝓝[>] 0) (𝓝 (1 + p)) := by
        simpa using (tendsto_const_nhds (x := 1 + p)).sub hid0
      exact hnum.div hden_lim (sub_pos.mpr hp1).ne'
    refine hlim2.congr' ?_
    have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := hid0.eventually (Iio_mem_nhds zero_lt_one)
    have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - p + 2 * ε + 2 * zf ε :=
      hden_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hp1))
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with ε hε hε1 hden
    have hrad : 0 ≤ (1 - p + 2 * ε) ^ 2 + 8 * ((1 + p) * ε - ε ^ 2) := by
      nlinarith [sq_nonneg (1 - p + 2 * ε), Set.mem_Ioi.mp hε]
    have hquad : 2 * zf ε ^ 2 + (1 - p + 2 * ε) * zf ε = (1 + p) * ε - ε ^ 2 := by
      dsimp only [zf]
      have hsq := Real.sq_sqrt hrad
      nlinarith [hsq]
    rw [div_eq_div_iff hden.ne' (Set.mem_Ioi.mp hε).ne']
    linarith
  let QC2 : ℝ → ℝ → ℝ := fun ε a =>
    (-3 / 4 : ℝ) + (-1 : ℝ) * ε + (-1 : ℝ) * ε * a + (1 : ℝ) * ε ^ 2 + (2 : ℝ) * ε ^ 2 * a +
    (1 : ℝ) * ε ^ 2 * a ^ 2 + (3 / 2 : ℝ) * p + (1 : ℝ) * p * a + (-2 : ℝ) * p * ε +
    (-3 : ℝ) * p * ε * a + (-1 : ℝ) * p * ε * a ^ 2 + (5 / 4 : ℝ) * p ^ 2 + (1 : ℝ) * p ^ 2 * a
  have hQC2_lim : Tendsto (fun ε => QC2 ε (zf ε / ε)) (𝓝[>] 0)
      (𝓝 ((-p ^ 3 + 7 * p ^ 2 + 13 * p - 3) / (4 * (1 - p)))) := by
    have hcont : Continuous (fun q : ℝ × ℝ => QC2 q.1 q.2) := by dsimp only [QC2]; fun_prop
    have h := tendsto_comp_prod₂ hcont hid0 hzf_div_lim
    have hval : QC2 0 ((1 + p) / (1 - p)) = (-p ^ 3 + 7 * p ^ 2 + 13 * p - 3) / (4 * (1 - p)) := by
      dsimp only [QC2]; field_simp [(sub_pos.mpr hp1).ne']; ring
    rwa [hval] at h
  have hev_QC2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < QC2 ε (zf ε / ε) :=
    hQC2_lim.eventually (Ioi_mem_nhds (div_pos hnum_pos (by linarith)))
  have hev_z : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zf ε < (1 - p) / 4 :=
    hzf_lim.eventually (Iio_mem_nhds (by linarith))
  have hev_ep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min p ((1 - p) / 4) :=
    hid0.eventually (Iio_mem_nhds (lt_min hp_pos (by linarith)))
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, ⟨⟨hε0, hQC2_pos⟩, hz_lt⟩, hε_lt⟩ :=
    (((hev_pos.and hev_QC2).and hev_z).and hev_ep).exists
  have hε_lt_p : ε < p := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_1p : ε < (1 - p) / 4 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  set z := zf ε
  have hrad : 0 < (1 - p + 2 * ε) ^ 2 + 8 * ((1 + p) * ε - ε ^ 2) := by nlinarith
  have hz_pos : 0 < z := by
    dsimp [z, zf]
    have hlt : 1 - p + 2 * ε < Real.sqrt ((1 - p + 2 * ε) ^ 2 + 8 * ((1 + p) * ε - ε ^ 2)) := calc
      1 - p + 2 * ε = Real.sqrt ((1 - p + 2 * ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((1 - p + 2 * ε) ^ 2 + 8 * ((1 + p) * ε - ε ^ 2)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  have hquad : 2 * z ^ 2 + (1 - p + 2 * ε) * z = (1 + p) * ε - ε ^ 2 := by
    dsimp only [z, zf]; have hsq := Real.sq_sqrt hrad.le; nlinarith [hsq]
  set c := (1 + p) / 2 + z
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  have hp_lt_c : p < c := by dsimp [c]; linarith
  set x₁ := (2 - c + p - ε) / 2
  set x₂ := (1 + c) / 2
  have hx1_pos : 0 < x₁ := by dsimp [x₁, c]; linarith [q.hr0]
  have hx2_lt : x₁ < x₂ := by
    dsimp [x₁, x₂, c]; linarith
  have hindiff : (c - (p - ε)) * x₁ = (c - p) * x₂ := by
    dsimp only [x₁, x₂, c]; linarith [hquad]
  let q' : APParam := APParam.mk (p - ε) 1 (by linarith) (by linarith [q.hr1]) le_rfl
  let θ' := unifStepVisit c 1 1 1 0 0 0
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have hF1 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' 0 v = if v ≤ c then 1 + v - c else 1 := by
    intro v hv
    rw [effDist_unifStepVisit_zero c 1 1 1 0 0 0 (by linarith [q.hr0]) hc_lt1.le le_rfl le_rfl _ _ _ _ hv]
    split_ifs with h1
    · rw [max_eq_right h1, max_eq_right hv.2]; ring
    · push Not at h1; rw [max_eq_left h1.le, max_eq_right hv.2]; ring
  have hF2 : ∀ v ∈ Icc (0 : ℝ) 1, effDist uniformM2N2 θ' (rivalIdx uniformM2N2) v =
      if v ≤ c then c else v := by
    intro v hv
    have hsum := duopoly_effDist_sum uniformM2N2 rfl θ' hv.2
    rw [uniformM2N2_F_eq hv.1, hF1 v hv] at hsum
    split_ifs at hsum ⊢ <;> linarith
  have hx1_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' 0 q'.r) (effDist uniformM2N2 θ' 0 q'.β) = x₁ := by
    rw [hpool]
    change (effDist uniformM2N2 θ' 0 (p - ε) + effDist uniformM2N2 θ' 0 1) / 2 = x₁
    rw [hF1 (p - ε) ⟨by linarith, by linarith⟩, hF1 1 ⟨zero_le_one, le_rfl⟩]
    simp only [show p - ε ≤ c by linarith, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
    dsimp [x₁]; ring
  have hx2_eq : poolAvg uniformM2N2.n (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) q.r)
      (effDist uniformM2N2 θ' (rivalIdx uniformM2N2) q.β) = x₂ := by
    rw [hpool, hβ, hF2 p ⟨q.hr0, q.hr1⟩, hF2 1 ⟨zero_le_one, le_rfl⟩]
    simp only [hp_lt_c.le, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
    dsimp [x₂]; ring
  have hq'r : q'.r = p - ε := rfl
  have hq'β : q'.β = 1 := rfl
  have hSR' : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q' q) θ' := by
    apply isSR_unifStepVisit
    · intro v hv
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
      unfold apSigma
      rcases le_or_gt v (p - ε) with hvp1 | hp1v
      · rw [surplus_zero_of_le_r uniformM2N2 (apMech q') _ hv.1.le (by rw [apMech_r, hq'r]; exact hvp1),
            surplus_zero_of_le_r uniformM2N2 (apMech q) _ hv.1.le (by rw [apMech_r]; linarith), sub_self]
      · rw [surplus_apMech_in_pool uniformM2N2 q' _ (vs_effDist_monotoneOn θ' 0)
              (fun _ h => effDist_nonneg θ' 0 h) (hq'r ▸ hp1v.le) (hq'β ▸ hv.2.le.trans hc_lt1.le), hx1_eq, hq'r]
        rcases le_or_gt v p with hvp | hpv
        · rw [surplus_zero_of_le_r uniformM2N2 (apMech q) _ hv.1.le (by rw [apMech_r]; exact hvp)]
          have h1 : 0 ≤ (v - (p - ε)) * x₁ := mul_nonneg (sub_nonneg.mpr hp1v.le) hx1_pos.le
          linarith
        · rw [surplus_apMech_in_pool uniformM2N2 q _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
                (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) hpv.le (by rw [hβ]; exact hv.2.le.trans hc_lt1.le), hx2_eq]
          have h1 : (v - (p - ε)) * x₁ - (v - p) * x₂ =
              ((c - (p - ε)) * x₁ - (c - p) * x₂) + (c - v) * (x₂ - x₁) := by ring
          have h2 : 0 ≤ (c - v) * (x₂ - x₁) := mul_nonneg (sub_nonneg.mpr hv.2.le) (sub_nonneg.mpr hx2_lt.le)
          linarith
    · intro v hv
      refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      unfold apSigma
      rw [surplus_apMech_in_pool uniformM2N2 q' _ (vs_effDist_monotoneOn θ' 0)
            (fun _ h => effDist_nonneg θ' 0 h) (by rw [hq'r]; linarith [hv.1]) (hq'β ▸ hv.2.le),
          surplus_apMech_in_pool uniformM2N2 q _ (vs_effDist_monotoneOn θ' (rivalIdx uniformM2N2))
            (fun _ h => effDist_nonneg θ' (rivalIdx uniformM2N2) h) (by linarith [hv.1]) (by rw [hβ]; exact hv.2.le),
          hx1_eq, hx2_eq, hq'r]
      have h1 : (v - (p - ε)) * x₁ - (v - p) * x₂ =
          ((c - (p - ε)) * x₁ - (c - p) * x₂) - (v - c) * (x₂ - x₁) := by ring
      have h2 : 0 ≤ (v - c) * (x₂ - x₁) := mul_nonneg (sub_nonneg.mpr hv.1.le) (sub_nonneg.mpr hx2_lt.le)
      linarith
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
    · intro v hv; exact absurd (lt_trans hv.1 hv.2) (lt_irrefl 1)
  refine ⟨q', θ', hSR', ?_⟩
  rw [unif_apRev_symm, hβ, sellerRev_apMech]
  unfold apRevFormula
  dsimp only
  rw [hq'r, hq'β, hF1 (p - ε) ⟨by linarith, by linarith⟩, hF1 1 ⟨zero_le_one, le_rfl⟩]
  simp only [show p - ε ≤ c by linarith, ↓reduceIte, show ¬ (1 : ℝ) ≤ c by linarith]
  rw [hpool, intervalIntegral.integral_same]
  have hn_eq : (uniformM2N2.n : ℝ) = 2 := by norm_num [uniformM2N2]
  have hpow2 : ∀ t : ℝ, t ^ uniformM2N2.n = t ^ 2 := fun _ => rfl
  rw [hn_eq, hpow2]
  have hdiff : ((2 : ℝ) * (p - ε) * ((1 + (p - ε) - c + 1) / 2) * (1 - (1 + (p - ε) - c)) -
      (2 : ℝ) * (1 - (p - ε)) * ((1 + (p - ε) - c + 1) / 2) * (1 - 1) + 1 - 1 * 1 ^ 2 - 0) -
      unifR0 p 1 = ε * QC2 ε (z / ε) := by
    dsimp only [c, QC2, unifR0]
    field_simp [hε0.ne']; ring
  have hprod_pos : 0 < ε * QC2 ε (z / ε) := mul_pos hε0 hQC2_pos
  linarith [hdiff]

/-- Case C of Theorem S4.1: Pure posted price `β = 1`, `0 ≤ p < 1`. -/
private lemma pure_ap_fail_posted (q : APParam) (hβ : q.β = 1) (hp1 : q.r < 1) :
    ∃ (q' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q' q) θ' ∧
      apRev uniformM2N2 rfl q q < sellerRev uniformM2N2 (apMech q') θ' 0 := by
  rcases lt_or_ge 0 (1 - 4 * q.r - q.r ^ 2) with hlow | hhigh
  · exact pure_ap_fail_posted_C1 q hβ hp1 hlow
  · exact pure_ap_fail_posted_C2 q hβ hp1 hhigh

/-- **Theorem S4.1 (`thm_pure_ap_fail_uniform_m2n2`)**: On the uniform duopoly two-buyer market
(`m = 2, n = 2, a = 0, F(v) = v, f(v) = 1`), for EVERY asking-price mechanism `p : APParam`
(`0 ≤ p.r ≤ p.β ≤ 1`), the symmetric pure profile `(apMech p, apMech p)` is NOT an equilibrium:
there exists a unilateral deviation `p' : APParam` and an explicit `IsSR` continuation `θ'`
earning strictly higher revenue than EVERY `IsSR` continuation at `(apMech p, apMech p)`. -/
theorem thm_pure_ap_fail_uniform_m2n2 (p : APParam) :
    ∃ (p' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' ∧
      apRev uniformM2N2 rfl p p < sellerRev uniformM2N2 (apMech p') θ' 0 ∧
      (∀ θ, IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p p) θ →
        sellerRev uniformM2N2 (apMech p) θ 0 < sellerRev uniformM2N2 (apMech p') θ' 0) := by
  suffices h : ∃ (p' : APParam) (θ' : VisitStrategy uniformM2N2),
      IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl p' p) θ' ∧
      apRev uniformM2N2 rfl p p < sellerRev uniformM2N2 (apMech p') θ' 0 by
    obtain ⟨p', θ', hSR', hlt⟩ := h
    exact ⟨p', θ', hSR', hlt, fun θ hSR => by rwa [apRev_eq_sellerRev uniformM2N2 rfl p p hSR]⟩
  have hseller0 : seller0 uniformM2N2 = (0 : Fin uniformM2N2.m) := Fin.ext rfl
  have hunif_eq : ∀ (q : APParam),
      sellerRev uniformM2N2 (apMech q) (unifVisit uniformM2N2) (seller0 uniformM2N2) =
        apRev uniformM2N2 rfl q q := fun q => by
    have hSR_u : IsSR uniformM2N2 (duopolyAPProfile uniformM2N2 rfl q q) (unifVisit uniformM2N2) := by
      unfold IsSR
      filter_upwards with v j k _
      have hG : effDist uniformM2N2 (unifVisit uniformM2N2) j =
          effDist uniformM2N2 (unifVisit uniformM2N2) k := by
        ext u; unfold effDist unifVisit; rfl
      have hprof : duopolyAPProfile uniformM2N2 rfl q q j = duopolyAPProfile uniformM2N2 rfl q q k := by
        unfold duopolyAPProfile; split_ifs <;> rfl
      rw [hG, hprof]
    rw [hseller0, apRev_eq_sellerRev uniformM2N2 rfl q q hSR_u]
  rcases eq_or_lt_of_le p.hrβ with hrβ_eq | hrβ_lt
  · -- Case A: Pure SPA (`p.r = p.β`) — directly from Theorem 3 / Theorem 4!
    rcases eq_or_lt_of_le p.hr0 with hr0_eq | hr0_pos
    · -- `p.r = p.β = 0`: invoke `theorem3_zero_reserve_fails`
      have hp0 : p = APParam.spa 0 le_rfl zero_le_one :=
        APParam.ext hr0_eq.symm (by change p.β = 0; linarith)
      obtain ⟨r₁, hr1_0, hr1_1, θ', hSR', hlt⟩ := theorem3_zero_reserve_fails uniformM2N2 rfl
      let p' := APParam.spa r₁ hr1_0.le hr1_1.le
      have hprof_eq : (fun j => if j = seller0 uniformM2N2 then SPA r₁ hr1_0.le hr1_1.le
          else SPA 0 le_rfl zero_le_one) = duopolyAPProfile uniformM2N2 rfl p' p := by
        ext j; dsimp only [duopolyAPProfile]
        rw [hseller0, hp0]
        split_ifs
        · exact (apMech_eq_SPA (p := p') rfl).symm
        · exact (apMech_eq_SPA (p := APParam.spa 0 le_rfl zero_le_one) rfl).symm
      rw [hprof_eq] at hSR'
      refine ⟨p', θ', hSR', ?_⟩
      rw [← hunif_eq p, hp0, apMech_eq_SPA (p := APParam.spa 0 le_rfl zero_le_one) rfl,
          apMech_eq_SPA (p := p') rfl, ← hseller0]
      exact hlt
    · rcases eq_or_lt_of_le p.hr1 with hr1_eq | hr1_lt
      · -- `p.r = p.β = 1`: invoke `theorem3_rho_one_fails` with `r₁ = 1/2`
        have hp1 : p = APParam.spa 1 zero_le_one le_rfl :=
          APParam.ext hr1_eq (by change p.β = 1; linarith)
        obtain ⟨hR0, hSR', hR1_pos⟩ := theorem3_rho_one_fails uniformM2N2 (r₁ := 1 / 2)
          (by change (0 : ℝ) < 1 / 2; norm_num) (by norm_num)
        let p' := APParam.spa (1 / 2) (by norm_num) (by norm_num)
        have hprof_eq : (fun j => if j = seller0 uniformM2N2 then SPA (1 / 2) (by norm_num) (by norm_num)
            else SPA 1 zero_le_one le_rfl) = duopolyAPProfile uniformM2N2 rfl p' p := by
          ext j; dsimp only [duopolyAPProfile]
          rw [hseller0, hp1]
          split_ifs
          · exact (apMech_eq_SPA (p := p') rfl).symm
          · exact (apMech_eq_SPA (p := APParam.spa 1 zero_le_one le_rfl) rfl).symm
        rw [hprof_eq] at hSR'
        refine ⟨p', exclVisit uniformM2N2, hSR', ?_⟩
        rw [← hunif_eq p, hp1, apMech_eq_SPA (p := APParam.spa 1 zero_le_one le_rfl) rfl,
            apMech_eq_SPA (p := p') rfl, ← hseller0]
        change sellerRev uniformM2N2 (SPA 1 zero_le_one le_rfl) (unifVisit uniformM2N2) (seller0 uniformM2N2) <
          sellerRev uniformM2N2 (SPA (1 / 2) (by norm_num) (by norm_num)) (exclVisit uniformM2N2) (seller0 uniformM2N2)
        rw [hR0]; exact hR1_pos
      · -- `0 < p.r = p.β < 1`: invoke `theorem3_asking_price_gain`
        have hpa : uniformM2N2.a ≤ p.r := p.hr0
        obtain ⟨β₀, hβ₀_mem, eOfβ, hSR_β, _, _, _, hev_gain⟩ :=
          theorem3_asking_price_gain uniformM2N2 hr0_pos hr1_lt hpa
        have hev_lt : ∀ᶠ β in 𝓝[>] p.r, β < β₀ :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds hβ₀_mem.1)
        have hev_gt : ∀ᶠ β in 𝓝[>] p.r, p.r < β := self_mem_nhdsWithin
        have : NeBot (𝓝[>] p.r) := nhdsWithin_Ioi_neBot le_rfl
        obtain ⟨β, ⟨hρβ, hβ_lt_β₀⟩, _, hβ1, hgain⟩ :=
          ((hev_gt.and hev_lt).and hev_gain).exists
        let p' := APParam.mk p.r β p.hr0 hρβ.le hβ1
        have hSR_b := (hSR_β β ⟨hρβ, hβ_lt_β₀⟩).2.2 hβ1
        have hprof_eq : askingProfile uniformM2N2 p.r β p.hr0 hρβ hβ1 =
            duopolyAPProfile uniformM2N2 rfl p' p := by
          ext j; dsimp only [askingProfile, duopolyAPProfile]
          rw [hseller0]
          split_ifs
          · exact (apMech_eq_askingMech (p := p') hρβ).symm
          · exact (apMech_eq_SPA (p := p) hrβ_eq).symm
        rw [hprof_eq] at hSR_b
        refine ⟨p', askingVisit uniformM2N2 p.r (eOfβ β), hSR_b, ?_⟩
        rw [← hunif_eq p, apMech_eq_SPA (p := p) hrβ_eq, apMech_eq_askingMech (p := p') hρβ, ← hseller0]
        have hp'r : p'.r = p.r := rfl
        have hp'β : p'.β = β := rfl
        simp only [hp'r, hp'β]
        linarith [hgain]
  · -- Strict asking price `p.r < p.β`
    rcases eq_or_lt_of_le p.hβ1 with hβ_eq1 | hβ_lt1
    · -- Case C: Pure posted price `p.β = 1`, `0 ≤ p.r < 1`
      exact pure_ap_fail_posted p hβ_eq1 (by linarith)
    · -- Case B: Interior asking price `0 ≤ p.r < p.β < 1`
      rcases lt_trichotomy (p.β ^ 2 - 2 * p.r * p.β - p.r ^ 2 - 2 * p.r) 0 with hneg | hzero | hpos
      · exact pure_ap_fail_interior_C_neg p hrβ_lt hβ_lt1 hneg
      · exact pure_ap_fail_interior_C_zero p hrβ_lt hβ_lt1 hzero
      · exact pure_ap_fail_interior_C_pos p hrβ_lt hβ_lt1 hpos

end UniformM2N2Impossibility

end AuctionCompetition
