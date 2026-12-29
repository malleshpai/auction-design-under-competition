import CompetingLotteries.ExPost
import CompetingLotteries.Equilibrium

/-!
# Every lottery is an anonymous incentive-compatible mechanism

The library `AuctionCompetition` bounds the revenue of a seller who deviates to an arbitrary
anonymous single-unit Bayesian incentive-compatible mechanism (`AnonymousBICMech`). This file
shows that a lottery over hierarchical mechanisms, together with any visit strategy, is such a
mechanism with the same interim surplus and the same revenue.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

open private bicFExt bicFExt_eq from AuctionCompetition.Remark1BIC
open private fExt fExt_eq_on_Icc from AuctionCompetition.FixedPointExistence

/-- Bids that are not positive are replaced by `-1`, the bid of a buyer who does not visit. -/
noncomputable def cleanBid (x : ℝ) : ℝ := if x ≤ 0 then -1 else x

lemma measurable_cleanBid : Measurable cleanBid :=
  Measurable.ite measurableSet_Iic measurable_const measurable_id

lemma cleanBid_of_pos {x : ℝ} (hx : 0 < x) : cleanBid x = x := by
  unfold cleanBid; rw [ite_eq_right (not_le.mpr hx)]

lemma map_cleanBid (M : Market) (θ : VisitStrategy M) :
    (bicEffMeasure M θ).map cleanBid = rivalBidMeasure M θ 0 := by
  unfold bicEffMeasure rivalBidMeasure
  rw [Measure.map_add _ _ measurable_cleanBid, Measure.map_smul,
    Measure.map_dirac' measurable_cleanBid]
  case hf => exact measurable_cleanBid.aemeasurable
  have h0 : cleanBid 0 = -1 := by unfold cleanBid; simp
  rw [h0]
  congr 1
  have hae : cleanBid =ᵐ[(volume.restrict (Icc M.a 1)).withDensity (bicDensity M θ)] id := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    change ∀ᵐ x ∂(volume.restrict (Icc M.a 1)), cleanBid x = id x
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with x hx hmem
    exact cleanBid_of_pos (lt_of_le_of_ne (M.ha0.trans hmem.1) (Ne.symm hx))
  rw [Measure.map_congr hae, Measure.map_id, ← withDensity_indicator measurableSet_Icc]
  congr 1
  funext u
  by_cases hu : u ∈ Icc M.a 1
  · simp only [Set.indicator_of_mem hu, bicDensity]
    rw [bicFExt_eq M hu, fExt_eq_on_Icc M hu]
  · simp [Set.indicator_of_notMem hu]

lemma map_cleanBid_pi (M : Market) (θ : VisitStrategy M) :
    (bicProdMeasure M θ).map (fun v k => cleanBid (v k)) = rivalBidProdMeasure M θ 0 := by
  have := bicEffMeasure_isProbabilityMeasure M θ
  have hP : IsProbabilityMeasure ((bicEffMeasure M θ).map cleanBid) := by
    rw [map_cleanBid]; infer_instance
  unfold bicProdMeasure rivalBidProdMeasure
  rw [Measure.pi_map_pi (fun _ => measurable_cleanBid.aemeasurable)]
  simp_rw [map_cleanBid]

/-! ### The ex-post winning rule of a lottery -/

/-- Ex-post winning probability in a realized mechanism, averaged over the priority order. -/
noncomputable def symWin {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * ∑ π : Equiv.Perm (Fin n), exPostWin m b π i

lemma card_perm_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))

lemma exPostWin_nonneg {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) : 0 ≤ exPostWin m b π i := by
  rcases priorityVickrey_exPostWin_mem m b π i with h | h <;> simp [h]

lemma symWin_nonneg {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (i : Fin n) :
    0 ≤ symWin m b i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => exPostWin_nonneg m b π i)

lemma sum_exPostWin_le_one {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : ∑ i, exPostWin m b π i ≤ 1 := by
  classical
  by_cases h : ∃ i, priorityWins m b π i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rcases priorityVickrey_exPostWin_mem m b π i with h | h <;> simp [h]
    · intro j _ hji
      unfold exPostWin
      rw [ite_eq_right fun hj => hji (priorityVickrey_atMostOne_winner m b π hj hi)]
    · simp
  · push Not at h
    have : ∀ i, exPostWin m b π i = 0 := fun i => by unfold exPostWin; rw [ite_eq_right (h i)]
    simp [this]

lemma sum_symWin_le_one {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) :
    ∑ i, symWin m b i ≤ 1 := by
  unfold symWin
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hc := card_perm_pos n
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), ∑ i, exPostWin m b π i
      ≤ (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => sum_exPostWin_le_one m b π)
          (by positivity)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div,
          inv_mul_cancel₀ hc.ne']

lemma symWin_le_one {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (i : Fin n) :
    symWin m b i ≤ 1 :=
  (Finset.single_le_sum (fun k _ => symWin_nonneg m b k) (Finset.mem_univ i)).trans
    (sum_symWin_le_one m b)

lemma exPostWin_comp {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (π σ : Equiv.Perm (Fin n))
    (i : Fin n) : exPostWin m (b ∘ σ) π i = exPostWin m b (π * σ⁻¹) (σ i) := by
  have : priorityWins m (b ∘ σ) π i ↔ priorityWins m b (π * σ⁻¹) (σ i) := by
    unfold priorityWins
    refine and_congr Iff.rfl ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have h1 := h (σ⁻¹ k) (fun h => hk (by rw [← h]; simp))
      simpa using h1
    · have h1 := h (σ k) (fun h => hk (σ.injective h))
      simpa using h1
  unfold exPostWin
  by_cases h : priorityWins m (b ∘ σ) π i
  · rw [ite_eq_left h, ite_eq_left (this.mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (this.mpr h')]

lemma symWin_comp {n : ℕ} (m : HierarchicalMech) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : symWin m (b ∘ σ) i = symWin m b (σ i) := by
  have h : ∑ π : Equiv.Perm (Fin n), exPostWin m (b ∘ σ) π i =
      ∑ π : Equiv.Perm (Fin n), exPostWin m b π (σ i) :=
    (Finset.sum_congr rfl fun π _ => exPostWin_comp m b π σ i).trans
      (Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun π => exPostWin m b π (σ i)))
  unfold symWin
  rw [h]

lemma measurable_symWin_joint {n : ℕ} (i : Fin n) :
    Measurable (fun p : HierarchicalMech × (Fin n → ℝ) => symWin p.1 p.2 i) := by
  unfold symWin
  exact (Finset.measurable_sum _ fun π _ => measurable_exPostWin_joint π i).const_mul _

lemma measurable_cleanVec {n : ℕ} : Measurable (fun (v : Fin n → ℝ) k => cleanBid (v k)) :=
  Measurable.of_eval fun k => measurable_cleanBid.comp (measurable_pi_apply k)

/-- Ex-post winning probability under a lottery: average over the mechanism drawn and the priority
order, with buyers whose type is not positive treated as absent. -/
noncomputable def lotQ {n : ℕ} (μ : Lottery) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if v i ≤ 0 then 0 else
    ∫ m, symWin m (fun k => cleanBid (v k)) i ∂(μ : Measure HierarchicalMech)

lemma integrable_symWin {n : ℕ} (μ : Lottery) (b : Fin n → ℝ) (i : Fin n) :
    Integrable (fun m => symWin m b i) (μ : Measure HierarchicalMech) := by
  refine Integrable.of_bound
    ((measurable_symWin_joint i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    1 (Eventually.of_forall fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (symWin_nonneg m b i)]
  exact symWin_le_one m b i

lemma lotQ_nonneg {n : ℕ} (μ : Lottery) (v : Fin n → ℝ) (i : Fin n) : 0 ≤ lotQ μ v i := by
  unfold lotQ
  split_ifs
  · exact le_rfl
  · exact integral_nonneg fun m => symWin_nonneg m _ i

lemma lotQ_sum_le_one {n : ℕ} (μ : Lottery) (v : Fin n → ℝ) : ∑ i, lotQ μ v i ≤ 1 := by
  have h1 : ∑ i, lotQ μ v i ≤
      ∑ i, ∫ m, symWin m (fun k => cleanBid (v k)) i ∂(μ : Measure HierarchicalMech) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold lotQ
    split_ifs
    · exact integral_nonneg fun m => symWin_nonneg m _ i
    · exact le_rfl
  refine h1.trans ?_
  rw [← integral_finsetSum _ fun i _ => integrable_symWin μ _ i]
  have h2 := integral_mono (integrable_finsetSum Finset.univ fun i _ =>
    integrable_symWin μ (fun k => cleanBid (v k)) i) (integrable_const (1 : ℝ))
    (fun m => sum_symWin_le_one m (fun k => cleanBid (v k)))
  simpa using h2

lemma lotQ_comp {n : ℕ} (μ : Lottery) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    lotQ μ (v ∘ σ) i = lotQ μ v (σ i) := by
  have : ∀ m, symWin m (fun k => cleanBid ((v ∘ σ) k)) i =
      symWin m (fun k => cleanBid (v k)) (σ i) := fun m =>
    symWin_comp m (fun k => cleanBid (v k)) σ i
  unfold lotQ
  rw [integral_congr_ae (Eventually.of_forall this)]
  rfl

lemma measurable_lotQ {n : ℕ} (μ : Lottery) (i : Fin n) : Measurable (fun v => lotQ μ v i) := by
  unfold lotQ
  refine Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const ?_
  have h : Measurable (fun p : (Fin n → ℝ) × HierarchicalMech =>
      symWin p.2 (fun k => cleanBid (p.1 k)) i) :=
    (measurable_symWin_joint i).comp
      (measurable_snd.prodMk (measurable_cleanVec.comp measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma measurable_symWin_update {n : ℕ} (i : Fin n) (u : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × HierarchicalMech =>
      symWin p.2 (Function.update p.1 i u) i) := by
  have hupd : Measurable (fun v : Fin n → ℝ => Function.update v i u) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable (fun p : (Fin n → ℝ) × HierarchicalMech =>
      (p.2, Function.update p.1 i u)) := measurable_snd.prodMk (hupd.comp measurable_fst)
  have h := (measurable_symWin_joint i).comp hg
  exact h

lemma lotQ_update {n : ℕ} (μ : Lottery) (v : Fin n → ℝ) (i : Fin n) {u : ℝ} (hu0 : 0 < u) :
    lotQ μ (Function.update v i u) i =
      ∫ m, symWin m (Function.update (fun k => cleanBid (v k)) i u) i
        ∂(μ : Measure HierarchicalMech) := by
  have h : (fun k => cleanBid (Function.update v i u k)) =
      Function.update (fun k => cleanBid (v k)) i u := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [cleanBid_of_pos hu0]
    · simp [Function.update_of_ne hk]
  unfold lotQ
  rw [Function.update_self, ite_eq_right (not_le.mpr hu0), h]

lemma integral_symWin_update (M : Market) (m : HierarchicalMech) (θ : VisitStrategy M)
    (i : Fin M.n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ b, symWin m (Function.update b i u) i ∂(rivalBidProdMeasure M θ 0) =
      alloc M m (effDist M θ 0) u := by
  have hupd : Measurable (fun v : Fin M.n → ℝ => Function.update v i u) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  rw [← priorityVickrey_interim_alloc_eq M m θ 0 i hu]
  unfold symWin interimAlloc
  rw [integral_const_mul, integral_finsetSum]
  intro π _
  refine Integrable.of_bound ((measurable_exPostWin_joint π i).comp
    (measurable_const.prodMk hupd)).aestronglyMeasurable 1 (Eventually.of_forall fun b => ?_)
  rcases priorityVickrey_exPostWin_mem m (Function.update b i u) π i with h | h <;> simp [h]

/-- The interim winning probability computed from the ex-post rule of a lottery is `lAlloc`. -/
lemma bicInterimAlloc_lotQ (M : Market) (μ : Lottery) (θ : VisitStrategy M) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    bicInterimAlloc M θ (lotQ μ) u = lAlloc M μ (effDist M θ 0) u := by
  have hupd : Measurable (fun v : Fin M.n → ℝ => Function.update v (bicPlayer0 M) u) :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  have hjoint := measurable_symWin_update (bicPlayer0 M) u
  have hG : StronglyMeasurable (fun b : Fin M.n → ℝ =>
      ∫ m, symWin m (Function.update b (bicPlayer0 M) u) (bicPlayer0 M)
        ∂(μ : Measure HierarchicalMech)) :=
    hjoint.stronglyMeasurable.integral_prod_right
  have hjint : Integrable (fun p : (Fin M.n → ℝ) × HierarchicalMech =>
      symWin p.2 (Function.update p.1 (bicPlayer0 M) u) (bicPlayer0 M))
      ((rivalBidProdMeasure M θ 0).prod (μ : Measure HierarchicalMech)) := by
    refine Integrable.of_bound hjoint.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (symWin_nonneg _ _ _)]
    exact symWin_le_one _ _ _
  unfold bicInterimAlloc
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => lotQ_nonneg μ _ _)
    ((measurable_lotQ μ _).comp hupd).aestronglyMeasurable,
    integral_congr_ae (Eventually.of_forall fun v => lotQ_update μ v (bicPlayer0 M) hu0)]
  have h2 := integral_map (μ := bicProdMeasure M θ) measurable_cleanVec.aemeasurable
    hG.aestronglyMeasurable
  rw [map_cleanBid_pi M θ] at h2
  rw [← h2, integral_integral_swap hjint]
  exact integral_congr_ae (Eventually.of_forall fun m =>
    integral_symWin_update M m θ (bicPlayer0 M) ⟨hu0.le, hu1⟩)

/-! ### The embedding -/

section Embedding

variable (M : Market) (μ : Lottery) (θ : VisitStrategy M)

/-- Reporting type `u` when the type is `v` gives at most the truthful surplus. -/
lemma report_le_lSurplus {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (j : Fin M.m) :
    v * lAlloc M μ (effDist M θ j) u - lPayment M μ (effDist M θ j) u ≤
      lSurplus M μ (effDist M θ j) v := by
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ v ≤ 1, 0 ≤ effDist M θ j v := fun v hv => effDist_nonneg θ j hv
  have hle : ∀ v ≤ 1, effDist M θ j v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have hx := lAlloc_monotoneOn M μ _ hmono hnn hle
  have hsub := lSurplus_sub M μ _ hmono hnn hle hu hv
  have key : (v - u) * lAlloc M μ (effDist M θ j) u ≤
      ∫ t in u..v, lAlloc M μ (effDist M θ j) t := by
    rcases le_total u v with huv | hvu
    · have h := intervalIntegral.integral_mono_on huv
        (intervalIntegrable_const (c := lAlloc M μ (effDist M θ j) u) (μ := volume))
        (lAlloc_intervalIntegrable M μ _ hmono hnn hle hu hv)
        (fun t ht => hx hu (ht.2.trans hv) ht.1)
      simpa using h
    · have h := intervalIntegral.integral_mono_on hvu
        (lAlloc_intervalIntegrable M μ _ hmono hnn hle hv hu)
        (intervalIntegrable_const (c := lAlloc M μ (effDist M θ j) u) (μ := volume))
        (fun t ht => hx (ht.2.trans hu) hu ht.2)
      rw [intervalIntegral.integral_symm]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
  unfold lPayment
  linarith

/-- A lottery together with a visit strategy, as an anonymous incentive-compatible mechanism. -/
noncomputable def lotteryBIC : AnonymousBICMech M where
  Msg := Icc M.a 1
  hMsg := ⟨⟨M.a, left_mem_Icc.mpr M.ha1.le⟩⟩
  xHat := fun u => lAlloc M μ (effDist M θ 0) u
  hxHat_mem := fun u =>
    ⟨lAlloc_nonneg M μ _ (fun _ hv => effDist_nonneg θ 0 hv) u.2.2,
      lAlloc_le_one M μ _ (vs_effDist_monotoneOn θ 0) (fun _ hv => effDist_nonneg θ 0 hv)
        (fun _ hv => effDist_le_one θ 0 hv) u.2.2⟩
  pHat := fun u => lPayment M μ (effDist M θ 0) u
  hsurp_bdd := ⟨lSurplus M μ (effDist M θ 0) M.a, by
    rintro _ ⟨u, rfl⟩; exact report_le_lSurplus M μ θ u.2.2 M.ha1.le 0⟩
  θ := θ
  Q := lotQ μ
  hQ_meas := fun i => measurable_lotQ μ i
  hQ_nonneg := lotQ_nonneg μ
  hQ_sum_le_one := lotQ_sum_le_one μ
  hQ_zero := fun v i h => by unfold lotQ; rw [ite_eq_left h.le]
  hQ_anon := lotQ_comp μ
  p1_eq := lPayment M μ (effDist M θ 0)
  hBIC_ub := by
    intro v hv u hu
    have hbdd : BddAbove (Set.range fun m : Icc M.a 1 =>
        u * lAlloc M μ (effDist M θ 0) m - lPayment M μ (effDist M θ 0) m) :=
      ⟨lSurplus M μ (effDist M θ 0) u, by
        rintro _ ⟨w, rfl⟩; exact report_le_lSurplus M μ θ w.2.2 hu.2 0⟩
    have hle := le_ciSup hbdd ⟨v, hv⟩
    rcases (M.ha0.trans hv.1).eq_or_lt with h0 | h0
    · have hz : bicInterimAlloc M θ (lotQ μ) v ≤ lAlloc M μ (effDist M θ 0) v := by
        have : bicInterimAlloc M θ (lotQ μ) v = 0 := by
          unfold bicInterimAlloc lotQ
          simp [← h0]
        rw [this]
        exact lAlloc_nonneg M μ _ (fun _ hv => effDist_nonneg θ 0 hv) hv.2
      have hu0 : 0 ≤ u := M.ha0.trans hu.1
      have := mul_le_mul_of_nonneg_left hz hu0
      simp only at hle
      linarith
    · rw [bicInterimAlloc_lotQ M μ θ h0 hv.2]; exact hle
  hBIC_opt := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with v hv0 hv _
    have h0 : 0 < v := lt_of_le_of_ne (M.ha0.trans hv.1) (Ne.symm hv0)
    have hbdd : BddAbove (Set.range fun m : Icc M.a 1 =>
        v * lAlloc M μ (effDist M θ 0) m - lPayment M μ (effDist M θ 0) m) :=
      ⟨lSurplus M μ (effDist M θ 0) v, by
        rintro _ ⟨w, rfl⟩; exact report_le_lSurplus M μ θ w.2.2 hv.2 0⟩
    have hle := le_ciSup hbdd ⟨v, hv⟩
    have hval : v * lAlloc M μ (effDist M θ 0) v - lPayment M μ (effDist M θ 0) v =
        lSurplus M μ (effDist M θ 0) v := by unfold lPayment; ring
    rw [bicInterimAlloc_lotQ M μ θ h0 hv.2]
    refine le_antisymm hle ?_
    rw [hval]
    have : Nonempty (Icc M.a 1) := ⟨⟨v, hv⟩⟩
    exact ciSup_le fun w => report_le_lSurplus M μ θ w.2.2 hv.2 0

lemma lotteryBIC_s1 {v : ℝ} (hv : v ∈ Icc M.a 1) :
    (lotteryBIC M μ θ).s1 v = lSurplus M μ (effDist M θ 0) v := by
  have hbdd : BddAbove (Set.range fun m : Icc M.a 1 =>
      v * lAlloc M μ (effDist M θ 0) m - lPayment M μ (effDist M θ 0) m) :=
    ⟨lSurplus M μ (effDist M θ 0) v, by
      rintro _ ⟨w, rfl⟩; exact report_le_lSurplus M μ θ w.2.2 hv.2 0⟩
  have hval : v * lAlloc M μ (effDist M θ 0) v - lPayment M μ (effDist M θ 0) v =
      lSurplus M μ (effDist M θ 0) v := by unfold lPayment; ring
  have : Nonempty (lotteryBIC M μ θ).Msg := (lotteryBIC M μ θ).hMsg
  refine le_antisymm (ciSup_le fun w => report_le_lSurplus M μ θ w.2.2 hv.2 0) ?_
  rw [← hval]
  exact le_ciSup hbdd ⟨v, hv⟩

lemma lotteryBIC_sellerRev : (lotteryBIC M μ θ).sellerRev = lSellerRev M μ θ 0 := rfl

end Embedding

end CompetingLotteries
