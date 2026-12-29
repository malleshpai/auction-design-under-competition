import CompetingLotteries.Lottery

/-!
# Lotteries as ex-post auctions

A realized hierarchical mechanism is implemented by ranking bids after replacing every bid inside
a pool by the same number, breaking ties by a uniformly random priority order, and charging the
winner their critical bid. This file shows that the interim winning probability and payment of a
lottery are the averages of the ex-post rules over the mechanism drawn, the priority order and the
rivals' effective bids, and that the ex-post winning rule is jointly measurable in the mechanism
and the bids.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-- The winning probability of a lottery is the average, over the mechanism drawn, of the interim
winning probability of the priority-order Vickrey rule. -/
theorem lAlloc_eq_average_exPost (M : Market) (μ : Lottery) (θ : VisitStrategy M) (j : Fin M.m)
    (i : Fin M.n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    lAlloc M μ (effDist M θ j) v =
      ∫ m, interimAlloc M m θ j i v ∂(μ : Measure HierarchicalMech) :=
  integral_congr_ae (Eventually.of_forall fun m =>
    (priorityVickrey_interim_alloc_eq M m θ j i hv).symm)

/-- The payment of a lottery is the average, over the mechanism drawn, of the interim payment of
the priority-order Vickrey rule. -/
theorem lPayment_eq_average_exPost (M : Market) (μ : Lottery) (θ : VisitStrategy M) (j : Fin M.m)
    (i : Fin M.n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    lPayment M μ (effDist M θ j) v =
      ∫ m, interimPayment M m θ j i v ∂(μ : Measure HierarchicalMech) := by
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ v ≤ 1, 0 ≤ effDist M θ j v := fun v hv => effDist_nonneg θ j hv
  have hle : ∀ v ≤ 1, effDist M θ j v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have h1 : ∀ m, interimPayment M m θ j i v =
      v * alloc M m (effDist M θ j) v - surplus M m (effDist M θ j) v := fun m =>
    priorityVickrey_interim_payment_eq M m θ j i hv
  simp_rw [h1]
  have hia := integrable_alloc M μ _ hmono hnn hle hv.2
  have his : Integrable (fun m => surplus M m (effDist M θ j) v) (μ : Measure HierarchicalMech) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) v)) := ⟨by simp [Real.volume_Ioc]⟩
    have hint : Integrable (fun p : HierarchicalMech × ℝ => alloc M p.1 (effDist M θ j) (min p.2 1))
        ((μ : Measure HierarchicalMech).prod (volume.restrict (Ioc 0 v))) := by
      refine Integrable.of_bound (measurable_alloc_clamped M hmono).aestronglyMeasurable 1
        (Eventually.of_forall fun p => ?_)
      have hp : min p.2 1 ≤ 1 := min_le_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (alloc_nonneg M p.1 _ hnn hp)]
      exact alloc_le_one M p.1 _ hnn hle hp
    refine hint.integral_prod_left.congr (Eventually.of_forall fun m => ?_)
    change ∫ u in Ioc 0 v, alloc M m (effDist M θ j) (min u 1) =
      ∫ u in (0 : ℝ)..v, alloc M m (effDist M θ j) u
    rw [intervalIntegral.integral_of_le hv.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [min_eq_left (hu.2.trans hv.2)]
  rw [integral_sub (hia.const_mul v) his, integral_const_mul,
    ← lSurplus_eq_integral M μ _ hmono hnn hle hv.1 hv.2]
  rfl

/-! ### Joint measurability of the ex-post winning rule -/

lemma measurable_ironedBid_joint :
    Measurable (fun p : HierarchicalMech × ℝ => ironedBid p.1 p.2) := by
  have hc : ∀ k, Measurable (fun p : HierarchicalMech × ℝ => poolCode p.1 k) :=
    fun k => (measurable_poolCode k).comp measurable_fst
  have hin : ∀ k, MeasurableSet {p : HierarchicalMech × ℝ |
      (poolCode p.1 k).1 < p.2 ∧ p.2 < (poolCode p.1 k).2} := fun k =>
    (measurableSet_lt (measurable_fst.comp (hc k)) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp (hc k)))
  have hmid : Measurable (fun q : ℝ × ℝ => (q.1 + q.2) / 2) :=
    (measurable_fst.add measurable_snd).div_const 2
  intro S hS
  have hset : (fun p : HierarchicalMech × ℝ => ironedBid p.1 p.2) ⁻¹' S =
      (⋃ k, {p : HierarchicalMech × ℝ |
            (poolCode p.1 k).1 < p.2 ∧ p.2 < (poolCode p.1 k).2} ∩
          {p | ((poolCode p.1 k).1 + (poolCode p.1 k).2) / 2 ∈ S}) ∪
       ((⋂ k, {p : HierarchicalMech × ℝ |
            (poolCode p.1 k).1 < p.2 ∧ p.2 < (poolCode p.1 k).2}ᶜ) ∩ {p | p.2 ∈ S}) := by
    ext ⟨m, x⟩
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_iUnion,
      mem_iInter]
    have hiff := exists_pool_iff m x (fun q => (q.1 + q.2) / 2 ∈ S)
    have hiff' := exists_pool_iff m x (fun _ => True)
    simp only [and_true] at hiff'
    rw [← hiff]
    by_cases hpool : ∃ I ∈ m.pools, I.α < x ∧ x < I.β
    · have h1 : ¬ ∀ k, ¬ ((poolCode m k).1 < x ∧ x < (poolCode m k).2) := by
        push Not; exact hiff'.mp hpool
      simp only [h1, false_and, or_false]
      obtain ⟨I, hI, hIx⟩ := hpool
      constructor
      · intro h; rw [ironedBid_in_pool m hI hIx] at h; exact ⟨I, hI, hIx, h⟩
      · rintro ⟨J, hJ, hJx, h⟩; rwa [ironedBid_in_pool m hJ hJx]
    · have h1 : ∀ k, ¬ ((poolCode m k).1 < x ∧ x < (poolCode m k).2) := fun k hk =>
        hpool (hiff'.mpr ⟨k, hk⟩)
      have h2 : ¬ ∃ I ∈ m.pools, (I.α < x ∧ x < I.β) ∧ (I.α + I.β) / 2 ∈ S := by
        rintro ⟨I, hI, hIx, _⟩; exact hpool ⟨I, hI, hIx⟩
      rw [ironedBid_off_pools m (fun I hI h => hpool ⟨I, hI, h⟩)]
      simp only [h2, false_or]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  rw [hset]
  exact (MeasurableSet.iUnion fun k => (hin k).inter ((hmid.comp (hc k)) hS)).union
    ((MeasurableSet.iInter fun k => (hin k).compl).inter (measurable_snd hS))

lemma measurable_exPostWin_joint {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Measurable (fun p : HierarchicalMech × (Fin n → ℝ) => exPostWin p.1 p.2 π i) := by
  classical
  have hb : ∀ j : Fin n, Measurable (fun p : HierarchicalMech × (Fin n → ℝ) => p.2 j) := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  have hr : Measurable (fun p : HierarchicalMech × (Fin n → ℝ) => p.1.r) :=
    measurable_r.comp measurable_fst
  have hI : ∀ j : Fin n,
      Measurable (fun p : HierarchicalMech × (Fin n → ℝ) => ironedBid p.1 (p.2 j)) := fun j =>
    measurable_ironedBid_joint.comp (measurable_fst.prodMk (hb j))
  have hset : MeasurableSet {p : HierarchicalMech × (Fin n → ℝ) | priorityWins p.1 p.2 π i} := by
    have : {p : HierarchicalMech × (Fin n → ℝ) | priorityWins p.1 p.2 π i} =
        {p : HierarchicalMech × (Fin n → ℝ) | p.1.r ≤ p.2 i} ∩
        ⋂ j, ⋂ (_ : j ≠ i), ({p : HierarchicalMech × (Fin n → ℝ) | p.2 j < p.1.r} ∪
          ({p | ironedBid p.1 (p.2 j) < ironedBid p.1 (p.2 i)} ∪
          ({p | ironedBid p.1 (p.2 j) = ironedBid p.1 (p.2 i)} ∩ {_p | π j < π i}))) := by
      ext p; simp [priorityWins]
    rw [this]
    refine (measurableSet_le hr (hb i)).inter ?_
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_lt (hb j) hr).union ((measurableSet_lt (hI j) (hI i)).union
        ((measurableSet_eq_fun (hI j) (hI i)).inter (MeasurableSet.const _)))
  unfold exPostWin
  exact Measurable.ite hset measurable_const measurable_const

end CompetingLotteries
