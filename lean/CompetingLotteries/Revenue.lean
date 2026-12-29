import CompetingLotteries.Bounds

/-!
# Revenue after a small change in the lottery

`Pert.revenue_eq` writes the revenue of seller `0` as an average over the reserve drawn by a rival,
plus a term from buyers who strictly prefer seller `0`. `Pert.revenue_expand` expands it to first
order in the extra traffic `u`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-! ### Averages over the reserve -/

section Avg

variable (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))

/-- Averaging `∫_r^1 ψ` over the reserve `r` gives `∫ H ψ`. -/
lemma avg_tail {ψ : ℝ → ℝ} (hψ : IntervalIntegrable ψ volume 0 1) :
    ∫ r, (∫ v in (r : ℝ)..1, ψ v) ∂(κ : Measure (Icc (0 : ℝ) 1)) =
      ∫ v in (0 : ℝ)..1, resCDF κ v * ψ v := by
  have hψ' : Integrable ψ (volume.restrict (Ioc (0 : ℝ) 1)) := hψ.1
  have hset : MeasurableSet {p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_snd
  have hint : Integrable (fun p : Icc (0 : ℝ) 1 × ℝ =>
      ({p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2}).indicator (fun p => ψ p.2) p)
      ((κ : Measure (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (hψ'.comp_snd (κ : Measure (Icc (0 : ℝ) 1))).indicator hset
  have h1 : ∀ r : Icc (0 : ℝ) 1, ∫ v in (r : ℝ)..1, ψ v =
      ∫ v in Ioc (0 : ℝ) 1,
        ({p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2}).indicator (fun p => ψ p.2) (r, v) := by
    intro r
    have h2 : ∀ v, ({p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2}).indicator (fun p => ψ p.2) (r, v) =
        (Ici (r : ℝ)).indicator ψ v := fun v => by
      by_cases h : (r : ℝ) ≤ v <;> simp [Set.indicator, h]
    simp_rw [h2]
    rw [setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le r.2.2]
    rcases r.2.1.eq_or_lt with h0 | h0
    · rw [← h0, inter_eq_left.mpr (fun v (hv : v ∈ Ioc (0 : ℝ) 1) => (hv.1.le : v ∈ Ici (0 : ℝ)))]
    · have h3 : Ioc (0 : ℝ) 1 ∩ Ici (r : ℝ) = Icc (r : ℝ) 1 := by
        ext v; exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨h0.trans_le hv.1, hv.2⟩, hv.1⟩⟩
      rw [h3, integral_Icc_eq_integral_Ioc]
  simp_rw [h1]
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have h5 : ∀ r : Icc (0 : ℝ) 1,
      ({p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2}).indicator (fun p => ψ p.2) (r, v) =
      ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v}).indicator (fun _ => ψ v) r := fun r => by
    by_cases h : (r : ℝ) ≤ v <;> simp [Set.indicator, h]
  simp_rw [h5]
  rw [integral_indicator_const _ (measurableSet_res_le v), smul_eq_mul]
  rfl

/-- Almost every reserve `r` satisfies `H(r) > 0`. -/
lemma ae_resCDF_pos : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), 0 < resCDF κ (r : ℝ) := by
  set Z : Set (Icc (0 : ℝ) 1) := {r | ¬ 0 < resCDF κ (r : ℝ)} with hZ
  rw [ae_iff]
  change (κ : Measure (Icc (0 : ℝ) 1)) Z = 0
  have hzero : ∀ r : Icc (0 : ℝ) 1, r ∈ Z → (κ : Measure (Icc (0 : ℝ) 1)) {s : Icc (0 : ℝ) 1 | (s : ℝ) ≤ r} = 0 := by
    intro r hr
    have h : resCDF κ (r : ℝ) = 0 := le_antisymm (not_lt.mp hr) (resCDF_nonneg κ _)
    exact (measureReal_eq_zero_iff (by finiteness)).mp h
  rcases Z.eq_empty_or_nonempty with h | hne
  · rw [h]; exact measure_empty
  obtain ⟨s, hs_mono, hs_tend, hs_mem⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove Z)
  by_cases hmax : sSup Z ∈ Z
  · exact measure_mono_null (fun r hr => le_csSup (OrderTop.bddAbove Z) hr) (hzero _ hmax)
  · refine measure_mono_null (t := ⋃ k, {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ s k}) (fun r hr => ?_)
      (measure_iUnion_null fun k => hzero _ (hs_mem k))
    have hlt : r < sSup Z :=
      lt_of_le_of_ne (le_csSup (OrderTop.bddAbove Z) hr) (fun h => hmax (h ▸ hr))
    obtain ⟨k, hk⟩ := (hs_tend.eventually (lt_mem_nhds hlt)).exists
    exact mem_iUnion.mpr ⟨k, hk.le⟩

lemma integrable_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Integrable (fun r : Icc (0 : ℝ) 1 => g r) (κ : Measure (Icc (0 : ℝ) 1)) :=
  (continuousOn_iff_continuous_domRestrict.mp hg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma continuousOn_tail {ψ : ℝ → ℝ} (hψ : IntervalIntegrable ψ volume 0 1) :
    ContinuousOn (fun r => ∫ v in r..1, ψ v) (Icc 0 1) := by
  have h := (continuousOn_const (c := ∫ v in (0 : ℝ)..1, ψ v)).sub
    (continuousOn_primitive zero_le_one hψ)
  refine h.congr fun r hr => ?_
  have hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, IntervalIntegrable ψ volume x y :=
    fun x hx y hy => hψ.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have := intervalIntegral.integral_add_adjacent_intervals
    (hs 0 ⟨le_rfl, zero_le_one⟩ r hr) (hs r hr 1 ⟨zero_le_one, le_rfl⟩)
  simp only [Pi.sub_apply]; linarith

end Avg

/-! ### Revenue from the visits to a rival -/

/-- Pointwise revenue at value `v` if rivals face the bid distribution `y` there. -/
noncomputable def jj (M : Market) (v y : ℝ) : ℝ :=
  y ^ (M.n - 1) * (v * M.f v - (1 - M.F v) + ((M.m : ℝ) - 1) * (1 - y)) +
    ((M.m : ℝ) - 1) / M.n * y ^ M.n

/-- Revenue, given that the reserve drawn by a rival is `r` and rivals face the distribution `G`. -/
noncomputable def Jr (M : Market) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ v in r..1, jj M v (G v)) + ((M.m : ℝ) - 1) / M.n * (r * G r ^ M.n - 1)

lemma jj_intervalIntegrable (M : Market) {G : ℝ → ℝ} (hG : ContinuousOn G (Iic 1)) {x y : ℝ}
    (hx : x ≤ 1) (hy : y ≤ 1) : IntervalIntegrable (fun v => jj M v (G v)) volume x y := by
  have hsub : uIcc x y ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hx hy)
  have hG' := hG.mono hsub
  have hF := M.F_continuousOn_Iic.mono hsub
  have h1 : IntervalIntegrable (fun v => M.f v * (G v ^ (M.n - 1) * v)) volume x y :=
    (M.f_intervalIntegrable hx hy).mul_continuousOn ((hG'.pow _).mul continuousOn_id)
  have h2 : IntervalIntegrable (fun v => G v ^ (M.n - 1) * (-(1 - M.F v) +
      ((M.m : ℝ) - 1) * (1 - G v)) + ((M.m : ℝ) - 1) / M.n * G v ^ M.n) volume x y :=
    (((hG'.pow _).mul (((continuousOn_const.sub hF).neg).add
      (continuousOn_const.mul (continuousOn_const.sub hG')))).add
      (continuousOn_const.mul (hG'.pow _))).intervalIntegrable
  refine (h1.add h2).congr fun v _ => ?_
  unfold jj; ring

lemma Jr_continuousOn (M : Market) {G : ℝ → ℝ} (hG : ContinuousOn G (Iic 1)) :
    ContinuousOn (Jr M G) (Icc 0 1) :=
  (continuousOn_tail (jj_intervalIntegrable M hG zero_le_one le_rfl)).add
    (continuousOn_const.mul ((continuousOn_id.mul
      ((hG.mono Icc_subset_Iic_self).pow _)).sub continuousOn_const))

lemma Jr_congr (M : Market) {G G' : ℝ → ℝ} {r : ℝ} (hr : r ≤ 1)
    (h : ∀ v ∈ Icc r 1, G v = G' v) : Jr M G r = Jr M G' r := by
  unfold Jr
  rw [h r ⟨le_rfl, hr⟩, intervalIntegral.integral_congr (g := fun v => jj M v (G' v))
    (fun v hv => by rw [uIcc_of_le hr] at hv; simp only [h v hv])]

namespace Pert

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ)

/-- Revenue from the winning-probability advantage of seller `0`. -/
noncomputable def E2 : ℝ := ∫ v in M.a..1, (v * P.φ v - P.S v) * (P.θ.θ 0 v * M.f v)

/-- Density of visits to a given rival. -/
noncomputable def fr (v : ℝ) : ℝ := (M.f v - P.θ.θ 0 v * M.f v) / ((M.m : ℝ) - 1)

lemma fr_intervalIntegrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable P.fr volume x y :=
  ((M.f_intervalIntegrable hx hy).sub (P.θ.mul_f_intervalIntegrable 0 hx hy)).div_const _

lemma Fr_sub {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : P.Fr y - P.Fr x = ∫ t in x..y, P.fr t := by
  unfold fr
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (M.f_intervalIntegrable hx hy)
    (P.θ.mul_f_intervalIntegrable 0 hx hy), M.integral_f hx hy, ← effDist_sub P.θ 0 hx hy]
  unfold Fr FrivOf F1
  ring

lemma Fr_one : P.Fr 1 = 1 := by
  rw [P.Fr_eq, M.A_one, P.u_one, zero_div, add_zero]

/-- The revenue integrand of seller `0` when they win as often as a rival would. -/
noncomputable def ψ (v : ℝ) : ℝ :=
  P.Fr v ^ (M.n - 1) * (v * (P.θ.θ 0 v * M.f v) - (1 - P.F1 v))

lemma ψ_intervalIntegrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable P.ψ volume x y := by
  have hsub : uIcc x y ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hx hy)
  have hFr := P.Fr_cont.mono hsub
  have h1 : IntervalIntegrable (fun v => P.θ.θ 0 v * M.f v * (P.Fr v ^ (M.n - 1) * v)) volume x y :=
    (P.θ.mul_f_intervalIntegrable 0 hx hy).mul_continuousOn ((hFr.pow _).mul continuousOn_id)
  have h2 : IntervalIntegrable (fun v => P.Fr v ^ (M.n - 1) * (1 - P.F1 v)) volume x y :=
    ((hFr.pow _).mul (continuousOn_const.sub (P.F1_cont.mono hsub))).intervalIntegrable
  refine (h1.sub h2).congr fun v _ => ?_
  unfold ψ; ring

lemma tail_ψ {r : ℝ} (hr1 : r ≤ 1) : ∫ v in r..1, P.ψ v = Jr M P.Fr r := by
  have hn := M.n_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hNn : M.n - 1 + 1 = M.n := by have := M.hn; omega
  have hcast : ((M.n - 1 : ℕ) : ℝ) + 1 = M.n := by rw [cast_n_sub_one]; ring
  have hFrc : ContinuousOn P.Fr (Icc r 1) := P.Fr_cont.mono Icc_subset_Iic_self
  have hpow := pow_indef hr1 (P.fr_intervalIntegrable hr1 le_rfl) hFrc
    (fun x hx => P.Fr_sub hr1 hx.2) (M.n - 1)
  have hgi : IntervalIntegrable (fun t => (((M.n - 1 : ℕ) : ℝ) + 1) *
      (P.Fr t ^ (M.n - 1) * P.fr t)) volume r 1 :=
    ((P.fr_intervalIntegrable hr1 le_rfl).continuousOn_mul
      (by rw [uIcc_of_le hr1]; exact hFrc.pow _)).const_mul _
  have hibp := vs_indef_integral_mul_sub hr1 (F := fun v => v) (f := fun _ => 1)
    (G := fun v => P.Fr v ^ (M.n - 1 + 1)) (g := fun t => (((M.n - 1 : ℕ) : ℝ) + 1) *
      (P.Fr t ^ (M.n - 1) * P.fr t)) intervalIntegrable_const hgi continuousOn_id (hFrc.pow _)
    (fun x _ => by simp) hpow
  rw [P.Fr_one, one_pow, hNn, hcast] at hibp
  have hjj := jj_intervalIntegrable M P.Fr_cont hr1 le_rfl
  have hi : IntervalIntegrable (fun t => 1 * P.Fr t ^ M.n +
      t * ((M.n : ℝ) * (P.Fr t ^ (M.n - 1) * P.fr t))) volume r 1 := by
    rw [hcast] at hgi
    refine IntervalIntegrable.add ?_ (hgi.continuousOn_mul continuousOn_id)
    exact (continuousOn_const.mul (by rw [uIcc_of_le hr1]; exact hFrc.pow _)).intervalIntegrable
  unfold Jr
  have hsum : ∫ v in r..1, P.ψ v = (∫ v in r..1, jj M v (P.Fr v)) -
      ((M.m : ℝ) - 1) / M.n * ∫ t in r..1, (1 * P.Fr t ^ M.n +
        t * ((M.n : ℝ) * (P.Fr t ^ (M.n - 1) * P.fr t))) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hjj (hi.const_mul _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hF1 : P.F1 v = M.F v + ((M.m : ℝ) - 1) * (1 - P.Fr v) := by
      unfold Fr FrivOf; field_simp; ring
    unfold ψ jj fr
    rw [hF1]
    field_simp
    ring
  rw [hsum, ← hibp]
  ring

/-- Revenue of seller `0` in a continuation. -/
lemma revenue_eq : lSellerRev M (mixL δ (randSPA κ) lam) P.θ 0 =
    (M.n : ℝ) * ((∫ r, Jr M P.Fr (r : ℝ) ∂(κ : Measure (Icc (0 : ℝ) 1))) + P.E2) := by
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  set H := resCDF κ
  have hxr := rrAlloc_intervalIntegrable M κ P.Fr_cont zero_le_one le_rfl
  have hθf := P.θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl
  have hsrc : ContinuousOn (rrSurplus M H P.Fr) (Icc 0 1) := continuousOn_primitive zero_le_one hxr
  have hF1c : ContinuousOn (fun v => 1 - P.F1 v) (Icc 0 1) :=
    continuousOn_const.sub (P.F1_cont.mono Icc_subset_Iic_self)
  -- integration by parts
  have hibp := vs_indef_integral_mul_sub zero_le_one (F := rrSurplus M H P.Fr)
    (f := rrAlloc M H P.Fr) (G := fun v => 1 - P.F1 v) (g := fun t => -(P.θ.θ 0 t * M.f t))
    hxr hθf.neg hsrc hF1c (fun x _ => by simp [rrSurplus])
    (fun x hx => by
      rw [intervalIntegral.integral_neg, ← effDist_sub P.θ 0 zero_le_one hx.2]; unfold F1; ring)
  have h10 : P.F1 1 = 1 := vs_effDist_one P.θ 0
  have h00 : rrSurplus M H P.Fr 0 = 0 := by simp [rrSurplus]
  rw [h10, h00, sub_self, mul_zero, zero_mul, sub_self] at hibp
  have hi1 : IntervalIntegrable (fun t => rrAlloc M H P.Fr t * (1 - P.F1 t)) volume 0 1 :=
    hxr.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])
  have hi2 : IntervalIntegrable (fun t => rrSurplus M H P.Fr t * -(P.θ.θ 0 t * M.f t)) volume 0 1 :=
    hθf.neg.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  have hi3 : IntervalIntegrable (fun t => rrAlloc M H P.Fr t * (t * (P.θ.θ 0 t * M.f t)))
      volume 0 1 := by
    have h1 : IntervalIntegrable (fun t => (P.θ.θ 0 t * M.f t) * (t * P.Fr t ^ (M.n - 1)))
        volume 0 1 := hθf.mul_continuousOn (continuousOn_id.mul
          ((P.Fr_cont.pow _).mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Iic_self)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
    have h2 : IntegrableOn (fun t => H t * ((P.θ.θ 0 t * M.f t) * (t * P.Fr t ^ (M.n - 1))))
        (Ioc 0 1) volume :=
      Integrable.bdd_mul (c := 1) h1 (resCDF_mono κ).measurable.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (resCDF_nonneg κ t)]; exact resCDF_le_one κ t)
    refine h2.congr (Eventually.of_forall fun t => ?_)
    simp only [rrAlloc]; ring
  have hJ : ∫ t in (0 : ℝ)..1, (t * rrAlloc M H P.Fr t - rrSurplus M H P.Fr t) *
      (P.θ.θ 0 t * M.f t) = ∫ t in (0 : ℝ)..1, H t * P.ψ t := by
    have e1 : ∫ t in (0 : ℝ)..1, (t * rrAlloc M H P.Fr t - rrSurplus M H P.Fr t) *
        (P.θ.θ 0 t * M.f t) = (∫ t in (0 : ℝ)..1, rrAlloc M H P.Fr t * (t * (P.θ.θ 0 t * M.f t))) +
          ∫ t in (0 : ℝ)..1, rrSurplus M H P.Fr t * -(P.θ.θ 0 t * M.f t) := by
      rw [← intervalIntegral.integral_add hi3 hi2]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have e2 : ∫ t in (0 : ℝ)..1, H t * P.ψ t =
        (∫ t in (0 : ℝ)..1, rrAlloc M H P.Fr t * (t * (P.θ.θ 0 t * M.f t))) -
          ∫ t in (0 : ℝ)..1, rrAlloc M H P.Fr t * (1 - P.F1 t) := by
      rw [← intervalIntegral.integral_sub hi3 hi1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [ψ, rrAlloc]; ring
    rw [intervalIntegral.integral_add hi1 hi2] at hibp
    rw [e1, e2]; linarith
  -- below `a` there are no buyers
  have hcut : ∀ g : ℝ → ℝ, IntervalIntegrable (fun t => g t * (P.θ.θ 0 t * M.f t)) volume 0 1 →
      ∫ t in M.a..1, g t * (P.θ.θ 0 t * M.f t) = ∫ t in (0 : ℝ)..1, g t * (P.θ.θ 0 t * M.f t) := by
    intro g hg
    have hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun t => g t * (P.θ.θ 0 t * M.f t)) volume x y :=
      fun x hx y hy => hg.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hs 0 ⟨le_rfl, zero_le_one⟩ M.a ⟨ha0, ha1⟩) (hs M.a ⟨ha0, ha1⟩ 1 ⟨zero_le_one, le_rfl⟩)]
    have : ∫ t in (0 : ℝ)..M.a, g t * (P.θ.θ 0 t * M.f t) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
      have hae : ∀ᵐ y : ℝ, y ≠ M.a := by simp [ae_iff, measure_singleton]
      filter_upwards [hae] with t ht hmem
      rw [uIoc_of_le ha0] at hmem
      rw [M.hf_below t (lt_of_le_of_ne hmem.2 ht), mul_zero, mul_zero]
    rw [this, zero_add]
  have hg1 : IntervalIntegrable (fun t => (t * rrAlloc M H P.Fr t - rrSurplus M H P.Fr t) *
      (P.θ.θ 0 t * M.f t)) volume 0 1 := by
    refine (hi3.add hi2).congr fun t _ => ?_
    ring
  have hSc := P.S_cont
  have hφi := P.φ_intervalIntegrable zero_le_one le_rfl
  have hg2' : IntervalIntegrable (fun v => (v * P.φ v - P.S v) * (P.θ.θ 0 v * M.f v)) volume 0 1 := by
    obtain ⟨B, hB0, hB⟩ := M.f_bddAbove
    have h1 : IntervalIntegrable (fun v => v * P.φ v - P.S v) volume 0 1 :=
      (hφi.continuousOn_mul continuousOn_id).sub
        (hSc.intervalIntegrable_of_Icc zero_le_one)
    have hbdd : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖P.θ.θ 0 v * M.f v‖ ≤ B := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun v hv => ?_
      by_cases hva : v < M.a
      · rw [M.hf_below v hva, mul_zero, norm_zero]; exact hB0.le
      · have hf0 := M.f_nonneg_Iic hv.2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (P.θ.hnonneg 0 v) hf0)]
        exact (mul_le_of_le_one_left hf0 (P.θ.le_one 0 ⟨not_lt.mp hva, hv.2⟩)).trans (hB v hv.2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
    exact Integrable.mul_bdd (c := B) h1 hθf.1.aestronglyMeasurable hbdd
  have hsub1 : IntervalIntegrable (fun t => (t * rrAlloc M H P.Fr t - rrSurplus M H P.Fr t) *
      (P.θ.θ 0 t * M.f t)) volume M.a 1 :=
    hg1.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ha1]; exact Icc_subset_Icc ha0 le_rfl)
  have hsub2 : IntervalIntegrable (fun v => (v * P.φ v - P.S v) * (P.θ.θ 0 v * M.f v))
      volume M.a 1 :=
    hg2'.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ha1]; exact Icc_subset_Icc ha0 le_rfl)
  have hmain : ∫ v in M.a..1, lPayment M (mixL δ (randSPA κ) lam) (effDist M P.θ 0) v *
      P.θ.θ 0 v * M.f v = (∫ t in M.a..1, (t * rrAlloc M H P.Fr t - rrSurplus M H P.Fr t) *
      (P.θ.θ 0 t * M.f t)) + P.E2 := by
    unfold E2
    rw [← intervalIntegral.integral_add hsub1 hsub2]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le ha1] at hv
    unfold lPayment
    have h1 := P.alloc_zero hv.2
    have h2 := P.surplus_zero (ha0.trans hv.1) hv.2
    unfold F1 at h1 h2
    rw [h1, h2]
    ring
  unfold lSellerRev
  rw [hmain, hcut _ hg1, hJ, ← avg_tail κ (P.ψ_intervalIntegrable zero_le_one le_rfl)]
  congr 3
  funext r
  exact P.tail_ψ r.2.2

end Pert

end CompetingLotteries
