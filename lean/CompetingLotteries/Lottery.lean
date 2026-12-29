import AuctionCompetition
import Batteries.Tactic.OpenPrivate

/-!
# Lotteries over hierarchical mechanisms

A strategy of a seller is a Borel probability measure on the set of hierarchical mechanisms.
This file puts a measurable structure on `HierarchicalMech`, defines the interim winning
probability, surplus, payment and revenue of a lottery as averages over the mechanism drawn,
and records the elementary facts about them.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

open private abs_alloc_sub_alloc_le from AuctionCompetition.FixedPointExistence

/-! ### The measurable structure -/

/-- Endpoints of the `k`-th pool of a mechanism, or the dummy value `(2, 2)` (outside `[0, 1]`)
if the mechanism has at most `k` pools. -/
def poolCode (m : HierarchicalMech) (k : ℕ) : ℝ × ℝ :=
  match m.pools[k]? with
  | some I => (I.α, I.β)
  | none => (2, 2)

/-- Encoding of a hierarchical mechanism by its reserve and the endpoints of its pools. -/
def enc (m : HierarchicalMech) : ℝ × (ℕ → ℝ × ℝ) := (m.r, poolCode m)

instance : MeasurableSpace HierarchicalMech := MeasurableSpace.comap enc inferInstance

lemma measurable_enc : Measurable enc := comap_measurable enc

lemma measurable_r : Measurable (fun m : HierarchicalMech => m.r) :=
  measurable_fst.comp measurable_enc

lemma measurable_poolCode (k : ℕ) : Measurable (fun m : HierarchicalMech => poolCode m k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp measurable_enc)

/-- A map into `HierarchicalMech` is measurable iff its reserve and pool endpoints are. -/
lemma measurable_to_mech {Ω : Type*} [MeasurableSpace Ω] {g : Ω → HierarchicalMech}
    (hr : Measurable fun ω => (g ω).r) (hp : ∀ k, Measurable fun ω => poolCode (g ω) k) :
    Measurable g :=
  measurable_comap_iff.mpr (hr.prodMk (Measurable.of_eval hp))

/-- The encoding is injective: it loses nothing about the mechanism. -/
lemma enc_injective : Function.Injective enc := by
  intro m m' h
  have hr : m.r = m'.r := congrArg Prod.fst h
  have hp : poolCode m = poolCode m' := congrArg Prod.snd h
  have key : ∀ (m m' : HierarchicalMech), poolCode m = poolCode m' → ∀ (k : ℕ) (I : Pool),
      m.pools[k]? = some I → m'.pools[k]? = some I := by
    intro m m' hp k I hI
    have hk := congrFun hp k
    have hβ : I.β ≤ 1 := (m.hpools_in I (List.mem_of_getElem? hI)).2
    unfold poolCode at hk
    rw [hI] at hk
    cases hJ : m'.pools[k]? with
    | none =>
      rw [hJ] at hk
      have : I.β = 2 := congrArg Prod.snd hk
      linarith
    | some J =>
      rw [hJ] at hk
      obtain ⟨α, β, h1⟩ := I
      obtain ⟨α', β', h2⟩ := J
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rfl
  have hpools : m.pools = m'.pools := by
    apply List.ext_getElem?
    intro k
    cases hI : m.pools[k]? with
    | some I => exact (key m m' hp k I hI).symm
    | none =>
      cases hJ : m'.pools[k]? with
      | none => rfl
      | some J => rw [key m' m hp.symm k J hJ] at hI; exact absurd hI (by simp)
  obtain ⟨r, h0, h1, p, h2, h3⟩ := m
  obtain ⟨r', h0', h1', p', h2', h3'⟩ := m'
  simp only at hr hpools
  subst hr; subst hpools; rfl

/-- Membership of a type in some pool, read off the encoding. -/
lemma exists_pool_iff (m : HierarchicalMech) (v : ℝ) (S : ℝ × ℝ → Prop) :
    (∃ I ∈ m.pools, (I.α < v ∧ v < I.β) ∧ S (I.α, I.β)) ↔
      ∃ k, ((poolCode m k).1 < v ∧ v < (poolCode m k).2) ∧ S (poolCode m k) := by
  constructor
  · rintro ⟨I, hI, h, hS⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hI
    exact ⟨k, by unfold poolCode; rw [hk]; exact ⟨h, hS⟩⟩
  · rintro ⟨k, h, hS⟩
    unfold poolCode at h hS
    cases hk : m.pools[k]? with
    | none => rw [hk] at h; simp only at h; linarith [h.1, h.2]
    | some I => rw [hk] at h hS; exact ⟨I, List.mem_of_getElem? hk, h, hS⟩

/-- Joint measurability of the interim allocation in the mechanism and the type. -/
lemma measurable_alloc_clamped (M : Market) {F : ℝ → ℝ} (hF : MonotoneOn F (Iic 1)) :
    Measurable (fun p : HierarchicalMech × ℝ => alloc M p.1 F (min p.2 1)) := by
  set G : ℝ → ℝ := fun v => F (min v 1) with hG
  have hGmeas : Measurable G := by
    have : Monotone G := fun x y hxy =>
      hF (mem_Iic.mpr (min_le_right x 1)) (mem_Iic.mpr (min_le_right y 1)) (min_le_min_right 1 hxy)
    exact this.measurable
  have hGeq : ∀ v ≤ 1, G v = F v := fun v hv => by simp [hG, min_eq_left hv]
  have hv : Measurable (fun p : HierarchicalMech × ℝ => min p.2 1) :=
    measurable_snd.min measurable_const
  have hr : Measurable (fun p : HierarchicalMech × ℝ => p.1.r) := measurable_r.comp measurable_fst
  have hc : ∀ k, Measurable (fun p : HierarchicalMech × ℝ => poolCode p.1 k) :=
    fun k => (measurable_poolCode k).comp measurable_fst
  have hpa : Measurable (fun q : ℝ × ℝ => poolAvg M.n (G q.1) (G q.2)) := by
    have h1 : Measurable (fun q : ℝ × ℝ => G q.1) := hGmeas.comp measurable_fst
    have h2 : Measurable (fun q : ℝ × ℝ => G q.2) := hGmeas.comp measurable_snd
    unfold poolAvg
    exact Measurable.ite (measurableSet_eq_fun h1 h2) (h1.pow_const _)
      (((h2.pow_const _).sub (h1.pow_const _)).div (measurable_const.mul (h2.sub h1)))
  have hin : ∀ k, MeasurableSet {p : HierarchicalMech × ℝ |
      (poolCode p.1 k).1 < min p.2 1 ∧ min p.2 1 < (poolCode p.1 k).2} := fun k =>
    (measurableSet_lt (measurable_fst.comp (hc k)) hv).inter
      (measurableSet_lt hv (measurable_snd.comp (hc k)))
  intro S hS
  have hset : (fun p : HierarchicalMech × ℝ => alloc M p.1 F (min p.2 1)) ⁻¹' S =
      ({p | min p.2 1 < p.1.r} ∩ {_p | (0 : ℝ) ∈ S}) ∪
      ({p | min p.2 1 < p.1.r}ᶜ ∩
        ((⋃ k, {p : HierarchicalMech × ℝ |
              (poolCode p.1 k).1 < min p.2 1 ∧ min p.2 1 < (poolCode p.1 k).2} ∩
            {p | poolAvg M.n (G (poolCode p.1 k).1) (G (poolCode p.1 k).2) ∈ S}) ∪
         ((⋂ k, {p : HierarchicalMech × ℝ |
              (poolCode p.1 k).1 < min p.2 1 ∧ min p.2 1 < (poolCode p.1 k).2}ᶜ) ∩
            {p | (G p.2) ^ (M.n - 1) ∈ S}))) := by
    ext ⟨m, v⟩
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_iUnion,
      mem_iInter]
    by_cases hlt : min v 1 < m.r
    · simp [alloc_below_r M m F hlt, hlt]
    · simp only [hlt, false_and, not_false_eq_true, true_and, false_or]
      have hiff := exists_pool_iff m (min v 1) (fun q => poolAvg M.n (G q.1) (G q.2) ∈ S)
      have hiff' := exists_pool_iff m (min v 1) (fun _ => True)
      simp only [and_true] at hiff'
      by_cases hpool : ∃ I ∈ m.pools, I.α < min v 1 ∧ min v 1 < I.β
      · have h1 : ¬ ∀ k, ¬ ((poolCode m k).1 < min v 1 ∧ min v 1 < (poolCode m k).2) := by
          push Not
          obtain ⟨k, hk⟩ := hiff'.mp hpool
          exact ⟨k, hk⟩
        simp only [h1, false_and, or_false]
        rw [← hiff]
        obtain ⟨I, hI, hIv⟩ := hpool
        have hIβ := (m.hpools_in I hI).2
        have hval : alloc M m F (min v 1) = poolAvg M.n (F I.α) (F I.β) :=
          alloc_in_pool M m F hI hIv
        constructor
        · intro h
          refine ⟨I, hI, hIv, ?_⟩
          rwa [hGeq _ (I.hαβ.le.trans hIβ), hGeq _ hIβ, ← hval]
        · rintro ⟨J, hJ, hJv, h⟩
          have hJβ := (m.hpools_in J hJ).2
          rw [hGeq _ (J.hαβ.le.trans hJβ), hGeq _ hJβ] at h
          rwa [alloc_in_pool M m F hJ hJv]
      · have h1 : ∀ k, ¬ ((poolCode m k).1 < min v 1 ∧ min v 1 < (poolCode m k).2) := by
          intro k hk
          exact hpool (hiff'.mpr ⟨k, hk⟩)
        have h2 : ¬ ∃ k, ((poolCode m k).1 < min v 1 ∧ min v 1 < (poolCode m k).2) ∧
            poolAvg M.n (G (poolCode m k).1) (G (poolCode m k).2) ∈ S := by
          rintro ⟨k, hk, _⟩; exact h1 k hk
        have h3 : alloc M m F (min v 1) = (F (min v 1)) ^ (M.n - 1) :=
          alloc_off_pools M m F (not_lt.mp hlt) (fun I hI h => hpool ⟨I, hI, h⟩)
        rw [h3]
        simp only [h2, false_or]
        exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  rw [hset]
  refine ((measurableSet_lt hv hr).inter (MeasurableSet.const _)).union
    ((measurableSet_lt hv hr).compl.inter ((MeasurableSet.iUnion fun k =>
      (hin k).inter ((hpa.comp (hc k)) hS)).union
      ((MeasurableSet.iInter fun k => (hin k).compl).inter
        (((hGmeas.comp measurable_snd).pow_const _) hS))))

lemma measurable_alloc_mech (M : Market) {F : ℝ → ℝ} (hF : MonotoneOn F (Iic 1)) {v : ℝ}
    (hv : v ≤ 1) : Measurable (fun m : HierarchicalMech => alloc M m F v) := by
  have h := (measurable_alloc_clamped M hF).comp
    (measurable_id.prodMk (measurable_const (a := v)))
  simpa [Function.comp_def, min_eq_left hv] using h

/-! ### Lotteries and their interim objects -/

/-- A strategy of a seller: a Borel probability measure on hierarchical mechanisms. -/
abbrev Lottery := ProbabilityMeasure HierarchicalMech

/-- Interim winning probability under a lottery: the average over the mechanism drawn. -/
noncomputable def lAlloc (M : Market) (μ : Lottery) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ m, alloc M m F v ∂(μ : Measure HierarchicalMech)

/-- Interim surplus under a lottery, `s(v) = ∫_0^v x`. -/
noncomputable def lSurplus (M : Market) (μ : Lottery) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..v, lAlloc M μ F u

/-- Expected payment of a type-`v` visitor under a lottery, `v x(v) - s(v)`. -/
noncomputable def lPayment (M : Market) (μ : Lottery) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * lAlloc M μ F v - lSurplus M μ F v

/-- Expected revenue of seller `j` when they offer the lottery `μ`. -/
noncomputable def lSellerRev (M : Market) (μ : Lottery) (θ : VisitStrategy M) (j : Fin M.m) : ℝ :=
  (M.n : ℝ) * ∫ v in M.a..1, lPayment M μ (effDist M θ j) v * θ.θ j v * M.f v

/-- Sequential rationality of a visit strategy after a profile of lotteries: almost every type
visits only sellers whose interim surplus is maximal. -/
def IsSRL (M : Market) (μs : Fin M.m → Lottery) (θ : VisitStrategy M) : Prop :=
  ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    ∀ j k : Fin M.m, 0 < θ.θ j v →
      lSurplus M (μs k) (effDist M θ k) v ≤ lSurplus M (μs j) (effDist M θ j) v

/-! ### Elementary properties -/

section Basic

variable (M : Market) (μ : Lottery) (F : ℝ → ℝ)

lemma integrable_alloc (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {v : ℝ} (hv : v ≤ 1) :
    Integrable (fun m => alloc M m F v) (μ : Measure HierarchicalMech) := by
  refine Integrable.of_bound (measurable_alloc_mech M hmono hv).aestronglyMeasurable 1
    (Eventually.of_forall fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (alloc_nonneg M m F hnonneg hv)]
  exact alloc_le_one M m F hnonneg hle1 hv

lemma lAlloc_nonneg (hnonneg : ∀ v ≤ 1, 0 ≤ F v) {v : ℝ} (hv : v ≤ 1) : 0 ≤ lAlloc M μ F v :=
  integral_nonneg fun m => alloc_nonneg M m F hnonneg hv

lemma lAlloc_le_one (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {v : ℝ} (hv : v ≤ 1) : lAlloc M μ F v ≤ 1 := by
  have h := integral_mono (integrable_alloc M μ F hmono hnonneg hle1 hv) (integrable_const (1 : ℝ))
    (fun m => alloc_le_one M m F hnonneg hle1 hv)
  simpa [lAlloc] using h

lemma lAlloc_monotoneOn (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) : MonotoneOn (lAlloc M μ F) (Iic 1) := fun _ hx _ hy hxy =>
  integral_mono (integrable_alloc M μ F hmono hnonneg hle1 hx)
    (integrable_alloc M μ F hmono hnonneg hle1 hy)
    (fun m => vs_alloc_monotoneOn M m F hmono hnonneg hx hy hxy)

lemma lAlloc_intervalIntegrable (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    IntervalIntegrable (lAlloc M μ F) volume u v := by
  have hsub : uIcc u v ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hu hv)
  exact ((lAlloc_monotoneOn M μ F hmono hnonneg hle1).mono hsub).intervalIntegrable

lemma lSurplus_sub (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    lSurplus M μ F v - lSurplus M μ F u = ∫ t in u..v, lAlloc M μ F t := by
  unfold lSurplus
  have h1 := lAlloc_intervalIntegrable M μ F hmono hnonneg hle1 zero_le_one hu
  have h2 := lAlloc_intervalIntegrable M μ F hmono hnonneg hle1 hu hv
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

lemma lSurplus_monotoneOn (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) : MonotoneOn (lSurplus M μ F) (Iic 1) := by
  intro u hu v hv huv
  have h := lSurplus_sub M μ F hmono hnonneg hle1 hu hv
  have h0 : 0 ≤ ∫ t in u..v, lAlloc M μ F t :=
    intervalIntegral.integral_nonneg huv fun t ht => lAlloc_nonneg M μ F hnonneg (ht.2.trans hv)
  linarith

lemma abs_lSurplus_sub_le (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    |lSurplus M μ F v - lSurplus M μ F u| ≤ |v - u| := by
  rw [lSurplus_sub M μ F hmono hnonneg hle1 hu hv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 1)
    (f := lAlloc M μ F) (fun t ht => by
      have ht1 : t ≤ 1 := ht.2.trans (max_le hu hv)
      rw [Real.norm_eq_abs, abs_of_nonneg (lAlloc_nonneg M μ F hnonneg ht1)]
      exact lAlloc_le_one M μ F hmono hnonneg hle1 ht1)
  simpa using h

lemma lSurplus_continuousOn (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) : ContinuousOn (lSurplus M μ F) (Iic 1) := by
  have : LipschitzOnWith 1 (lSurplus M μ F) (Iic 1) :=
    LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact abs_lSurplus_sub_le M μ F hmono hnonneg hle1 hy hx
  exact this.continuousOn

/-- Fubini: the surplus of a lottery is the average of the surpluses of its mechanisms. -/
lemma lSurplus_eq_integral (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v)
    (hle1 : ∀ v ≤ 1, F v ≤ 1) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    lSurplus M μ F v = ∫ m, surplus M m F v ∂(μ : Measure HierarchicalMech) := by
  unfold lSurplus surplus lAlloc
  simp only [intervalIntegral.integral_of_le hv0]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) v)) := ⟨by simp [Real.volume_Ioc]⟩
  have hclamp : ∀ m : HierarchicalMech, ∀ u ∈ Ioc (0 : ℝ) v,
      alloc M m F u = alloc M m F (min u 1) := fun m u hu => by
    rw [min_eq_left (hu.2.trans hv1)]
  have h1 : ∫ u in Ioc 0 v, ∫ m, alloc M m F u ∂(μ : Measure HierarchicalMech) =
      ∫ u in Ioc 0 v, ∫ m, alloc M m F (min u 1) ∂(μ : Measure HierarchicalMech) :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      integral_congr_ae (Eventually.of_forall fun m => hclamp m u hu)
  have h2 : ∀ m : HierarchicalMech, ∫ u in Ioc 0 v, alloc M m F u =
      ∫ u in Ioc 0 v, alloc M m F (min u 1) := fun m =>
    setIntegral_congr_fun measurableSet_Ioc fun u hu => hclamp m u hu
  rw [h1]; simp_rw [h2]
  have hint : Integrable (fun p : ℝ × HierarchicalMech => alloc M p.2 F (min p.1 1))
      ((volume.restrict (Ioc 0 v)).prod (μ : Measure HierarchicalMech)) := by
    refine Integrable.of_bound
      ((measurable_alloc_clamped M hmono).comp measurable_swap).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    have hp : min p.1 1 ≤ 1 := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (alloc_nonneg M p.2 F hnonneg hp)]
    exact alloc_le_one M p.2 F hnonneg hle1 hp
  exact integral_integral_swap hint

end Basic

/-- The winning probability of a lottery is Lipschitz in the effective distribution, with the
same constant `n - 1` for every lottery. -/
lemma abs_lAlloc_sub_lAlloc_le (M : Market) (μ : Lottery) {F₁ F₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono₁ : MonotoneOn F₁ (Iic 1)) (hmono₂ : MonotoneOn F₂ (Iic 1))
    (hF₁ : ∀ v ≤ 1, F₁ v ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ v ≤ 1, F₂ v ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ v ≤ 1, |F₁ v - F₂ v| ≤ δ) {v : ℝ} (hv : v ≤ 1) :
    |lAlloc M μ F₁ v - lAlloc M μ F₂ v| ≤ ((M.n : ℝ) - 1) * δ := by
  unfold lAlloc
  rw [← integral_sub
    (integrable_alloc M μ F₁ hmono₁ (fun x hx => (hF₁ x hx).1) (fun x hx => (hF₁ x hx).2) hv)
    (integrable_alloc M μ F₂ hmono₂ (fun x hx => (hF₂ x hx).1) (fun x hx => (hF₂ x hx).2) hv)]
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure HierarchicalMech))
    (f := fun m => alloc M m F₁ v - alloc M m F₂ v) (C := ((M.n : ℝ) - 1) * δ)
    (Eventually.of_forall fun m => abs_alloc_sub_alloc_le M m hδ hF₁ hF₂ hdiff hv)
  simpa using h

lemma abs_lSurplus_sub_lSurplus_le (M : Market) (μ : Lottery) {F₁ F₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono₁ : MonotoneOn F₁ (Iic 1)) (hmono₂ : MonotoneOn F₂ (Iic 1))
    (hF₁ : ∀ v ≤ 1, F₁ v ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ v ≤ 1, F₂ v ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ v ≤ 1, |F₁ v - F₂ v| ≤ δ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |lSurplus M μ F₁ v - lSurplus M μ F₂ v| ≤ ((M.n : ℝ) - 1) * δ := by
  unfold lSurplus
  have h1 := lAlloc_intervalIntegrable M μ F₁ hmono₁ (fun x hx => (hF₁ x hx).1)
    (fun x hx => (hF₁ x hx).2) zero_le_one hv1
  have h2 := lAlloc_intervalIntegrable M μ F₂ hmono₂ (fun x hx => (hF₂ x hx).1)
    (fun x hx => (hF₂ x hx).2) zero_le_one hv1
  rw [← intervalIntegral.integral_sub h1 h2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v)
    (C := ((M.n : ℝ) - 1) * δ) (f := fun u => lAlloc M μ F₁ u - lAlloc M μ F₂ u)
    (fun t ht => by
      have ht1 : t ≤ 1 := ht.2.trans (max_le zero_le_one hv1)
      exact abs_lAlloc_sub_lAlloc_le M μ hδ hmono₁ hmono₂ hF₁ hF₂ hdiff ht1)
  have hnn : 0 ≤ ((M.n : ℝ) - 1) * δ := mul_nonneg M.n_sub_one_pos_real.le hδ
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hv0] at h
  nlinarith

/-! ### Deterministic mechanisms as degenerate lotteries -/

/-- The degenerate lottery on a single mechanism. -/
noncomputable def det (m : HierarchicalMech) : Lottery := ⟨Measure.dirac m, inferInstance⟩

lemma lAlloc_det (M : Market) (m : HierarchicalMech) {F : ℝ → ℝ} (hmono : MonotoneOn F (Iic 1))
    {v : ℝ} (hv : v ≤ 1) : lAlloc M (det m) F v = alloc M m F v := by
  unfold lAlloc det
  exact integral_dirac' _ _ (measurable_alloc_mech M hmono hv).stronglyMeasurable

lemma lSurplus_det (M : Market) (m : HierarchicalMech) {F : ℝ → ℝ} (hmono : MonotoneOn F (Iic 1))
    {v : ℝ} (hv : v ≤ 1) : lSurplus M (det m) F v = surplus M m F v := by
  unfold lSurplus surplus
  exact intervalIntegral.integral_congr fun u hu =>
    lAlloc_det M m hmono (hu.2.trans (max_le zero_le_one hv))

lemma lPayment_det (M : Market) (m : HierarchicalMech) {F : ℝ → ℝ} (hmono : MonotoneOn F (Iic 1))
    {v : ℝ} (hv : v ≤ 1) : lPayment M (det m) F v = payment M m F v := by
  unfold lPayment payment
  rw [lAlloc_det M m hmono hv, lSurplus_det M m hmono hv]

lemma lSellerRev_det (M : Market) (m : HierarchicalMech) (θ : VisitStrategy M) (j : Fin M.m) :
    lSellerRev M (det m) θ j = sellerRev M m θ j := by
  unfold lSellerRev sellerRev
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le M.ha1.le] at hv
  rw [lPayment_det M m (vs_effDist_monotoneOn θ j) hv.2]

lemma isSRL_det_iff (M : Market) (ms : Fin M.m → HierarchicalMech) (θ : VisitStrategy M) :
    IsSRL M (fun j => det (ms j)) θ ↔ IsSR M ms θ := by
  unfold IsSRL IsSR
  rw [ae_restrict_iff' measurableSet_Icc, ae_restrict_iff' measurableSet_Icc]
  refine eventually_congr (Eventually.of_forall fun v => ?_)
  refine forall_congr' fun hv => ?_
  simp only [lSurplus_det M _ (vs_effDist_monotoneOn θ _) hv.2]

/-! ### Second price auctions with a random reserve -/

/-- The second price auction with reserve `r ∈ [0, 1]`, as a function of a point of `[0, 1]`. -/
def spaMap (r : Icc (0 : ℝ) 1) : HierarchicalMech := SPA r r.2.1 r.2.2

lemma measurable_spaMap : Measurable spaMap := by
  refine measurable_to_mech measurable_subtype_coe fun k => ?_
  have : (fun r : Icc (0 : ℝ) 1 => poolCode (spaMap r) k) = fun _ => (2, 2) := by
    funext r; simp [poolCode, spaMap, SPA]
  rw [this]; exact measurable_const

/-- `SPA(H)`: a second price auction whose reserve is drawn from the distribution `κ`. -/
noncomputable def randSPA (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Lottery :=
  κ.map spaMap

/-- Distribution function of the random reserve. -/
noncomputable def resCDF (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (v : ℝ) : ℝ :=
  (κ : Measure (Icc (0 : ℝ) 1)).real {r | (r : ℝ) ≤ v}

/-- Under `SPA(H)` a visitor of type `v` wins with probability `H(v) F(v)^{n-1}`. -/
lemma lAlloc_randSPA (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Iic 1)) {v : ℝ} (hv : v ≤ 1) :
    lAlloc M (randSPA κ) F v = rrAlloc M (resCDF κ) F v := by
  unfold lAlloc randSPA rrAlloc resCDF
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_spaMap.aemeasurable
      (measurable_alloc_mech M hmono hv).aestronglyMeasurable]
  have hset : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have h : ∀ r : Icc (0 : ℝ) 1, alloc M (spaMap r) F v =
      ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v}).indicator (fun _ => (F v) ^ (M.n - 1)) r := by
    intro r
    unfold spaMap
    rw [alloc_SPA]
    by_cases hr : v < r
    · rw [ite_eq_left hr, Set.indicator_of_notMem (by simpa using hr)]
    · rw [ite_eq_right hr, Set.indicator_of_mem (by simpa using hr)]
  simp_rw [h]
  rw [integral_indicator_const _ hset, smul_eq_mul]

lemma lSurplus_randSPA (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Iic 1)) {v : ℝ} (hv : v ≤ 1) :
    lSurplus M (randSPA κ) F v = rrSurplus M (resCDF κ) F v := by
  unfold lSurplus rrSurplus
  exact intervalIntegral.integral_congr fun u hu =>
    lAlloc_randSPA M κ hmono (hu.2.trans (max_le zero_le_one hv))

lemma lSellerRev_randSPA (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))
    (θ : VisitStrategy M) (j : Fin M.m) :
    lSellerRev M (randSPA κ) θ j = rrSellerRev M (resCDF κ) θ j := by
  unfold lSellerRev rrSellerRev
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le M.ha1.le] at hv
  unfold lPayment rrPayment
  rw [lAlloc_randSPA M κ (vs_effDist_monotoneOn θ j) hv.2,
    lSurplus_randSPA M κ (vs_effDist_monotoneOn θ j) hv.2]

/-- A degenerate reserve distribution gives back the deterministic auction. -/
lemma randSPA_dirac (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    randSPA ⟨Measure.dirac ⟨r, hr0, hr1⟩, inferInstance⟩ = det (SPA r hr0 hr1) := by
  apply Subtype.ext
  change Measure.map spaMap (Measure.dirac (⟨r, hr0, hr1⟩ : Icc (0 : ℝ) 1)) = Measure.dirac _
  rw [Measure.map_dirac' measurable_spaMap]
  rfl

/-! ### The reserve distribution `H*` -/

/-- `H*` as a Stieltjes function. -/
noncomputable def hStarStieltjes (M : Market) : StieltjesFunction ℝ where
  toFun := HStar M
  mono' := HStar_mono M
  right_continuous' := fun _ => (HStar_continuous M).continuousWithinAt

lemma hStarStieltjes_tendsto_atBot (M : Market) : Tendsto (hStarStieltjes M) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun _ hv =>
    (HStar_of_le_zero M hv).symm)

lemma hStarStieltjes_tendsto_atTop (M : Market) : Tendsto (hStarStieltjes M) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hv =>
    (HStar_of_rrVStar_le M ((rrVStar_mem_Icc M).2.trans hv)).symm)

/-- The distribution `H*` as a probability measure on reserves in `[0, 1]`. -/
noncomputable def kStar (M : Market) : ProbabilityMeasure (Icc (0 : ℝ) 1) :=
  ⟨(hStarStieltjes M).measure.map (projIcc 0 1 zero_le_one), by
    have := (hStarStieltjes M).isProbabilityMeasure (hStarStieltjes_tendsto_atBot M)
      (hStarStieltjes_tendsto_atTop M)
    infer_instance⟩

/-- The distribution function of `kStar M` is `H*`. -/
lemma resCDF_kStar (M : Market) (v : ℝ) : resCDF (kStar M) v = HStar M v := by
  have hset : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} :=
    measurableSet_le measurable_subtype_coe measurable_const
  unfold resCDF kStar
  change ((hStarStieltjes M).measure.map (projIcc 0 1 zero_le_one)).real _ = _
  rw [map_measureReal_apply continuous_projIcc.measurable hset]
  have hP := (hStarStieltjes M).isProbabilityMeasure (hStarStieltjes_tendsto_atBot M)
    (hStarStieltjes_tendsto_atTop M)
  rcases lt_or_ge v 0 with hv0 | hv0
  · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = ∅ := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hv0.trans_le (projIcc (0 : ℝ) 1 zero_le_one x).2.1
    rw [this, measureReal_empty, HStar_of_le_zero M hv0.le]
  · rcases le_or_gt 1 v with hv1 | hv1
    · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = univ := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
        exact (projIcc (0 : ℝ) 1 zero_le_one x).2.2.trans hv1
      rw [this, probReal_univ, HStar_of_rrVStar_le M ((rrVStar_mem_Icc M).2.trans hv1)]
    · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = Iic v := by
        ext x
        simp only [mem_preimage, mem_ofPred_eq, mem_Iic, coe_projIcc]
        constructor
        · intro h
          rcases min_le_iff.mp ((le_max_right _ _).trans h) with h | h
          · linarith
          · exact h
        · exact fun h => max_le hv0 ((min_le_right _ _).trans h)
      rw [this, measureReal_def, StieltjesFunction.measure_Iic _ (hStarStieltjes_tendsto_atBot M),
        sub_zero, ENNReal.toReal_ofReal]
      · rfl
      · exact HStar_nonneg M v

/-- `SPA(H*)`. -/
noncomputable def spaHStar (M : Market) : Lottery := randSPA (kStar M)

lemma lAlloc_spaHStar (M : Market) {F : ℝ → ℝ} (hmono : MonotoneOn F (Iic 1)) {v : ℝ}
    (hv : v ≤ 1) : lAlloc M (spaHStar M) F v = rrAlloc M (HStar M) F v := by
  rw [spaHStar, lAlloc_randSPA M _ hmono hv, funext (resCDF_kStar M)]

lemma lSurplus_spaHStar (M : Market) {F : ℝ → ℝ} (hmono : MonotoneOn F (Iic 1)) {v : ℝ}
    (hv : v ≤ 1) : lSurplus M (spaHStar M) F v = rrSurplus M (HStar M) F v := by
  rw [spaHStar, lSurplus_randSPA M _ hmono hv, funext (resCDF_kStar M)]

lemma lSellerRev_spaHStar (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    lSellerRev M (spaHStar M) θ j = rrSellerRev M (HStar M) θ j := by
  rw [spaHStar, lSellerRev_randSPA M _ θ j, funext (resCDF_kStar M)]

end CompetingLotteries
