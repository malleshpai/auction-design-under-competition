import CompetingLotteries.Average

/-!
# The reserve has no atoms above `a`

At an atom `y`, a seller can pool the buyers just around `y` whenever he draws a reserve below
`y`. This attracts buyers with values close to `y`, and it costs little, since the pool is narrow.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}

/-- Draw a reserve `r`, and add the pool `(y₀, β)` if `r ≤ y₀`. -/
noncomputable def poolMap (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) (r : Icc (0 : ℝ) 1) :
    HierarchicalMech :=
  if hr : (r : ℝ) ≤ y₀ then
    { r := r, hr0 := r.2.1, hr1 := r.2.2, pools := [⟨y₀, β, h⟩],
      hpools_in := by
        intro I hI
        rw [List.mem_singleton] at hI
        subst hI; exact ⟨hr, hβ⟩
      hpools_disj := List.pairwise_singleton _ _ }
  else SPA r r.2.1 r.2.2

lemma poolMap_r (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) (r : Icc (0 : ℝ) 1) :
    (poolMap y₀ β h hβ r).r = r := by
  unfold poolMap; split_ifs <;> rfl

lemma measurable_poolMap (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) :
    Measurable (poolMap y₀ β h hβ) := by
  refine measurable_to_mech ?_ fun k => ?_
  · simp_rw [poolMap_r]; exact measurable_subtype_coe
  · have : (fun r : Icc (0 : ℝ) 1 => poolCode (poolMap y₀ β h hβ r) k) =
        fun r : Icc (0 : ℝ) 1 => if (r : ℝ) ≤ y₀ then (if k = 0 then (y₀, β) else (2, 2)) else (2, 2) := by
      funext r
      unfold poolMap
      split_ifs with h1 h2
      · subst h2; simp [poolCode]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp [poolCode]
      · simp [poolCode, SPA]
    rw [this]
    exact Measurable.ite (measurableSet_res_le y₀) measurable_const measurable_const

lemma alloc_poolMap (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) (r : Icc (0 : ℝ) 1) (F : ℝ → ℝ) (v : ℝ) :
    alloc M (poolMap y₀ β h hβ r) F v =
      (if (r : ℝ) ≤ v then F v ^ (M.n - 1) else 0) +
        (if (r : ℝ) ≤ y₀ then
          (if y₀ < v ∧ v < β then poolAvg M.n (F y₀) (F β) - F v ^ (M.n - 1) else 0) else 0) := by
  unfold poolMap
  by_cases h1 : (r : ℝ) ≤ y₀
  · rw [dite_eq_left h1, ite_eq_left h1]
    unfold alloc
    by_cases h2 : v < r
    · have h3 : ¬ (y₀ < v ∧ v < β) := fun h' => by linarith [h'.1]
      simp only [h2, not_le.mpr h2, h3, ite_true, ite_false, add_zero]
    · by_cases h3 : y₀ < v ∧ v < β
      · simp [h2, not_lt.mp h2, h3.1, h3.2]
      · have h3' : ¬ (y₀ < v ∧ v < β) := h3
        rw [ite_eq_right h2, ite_eq_left (not_lt.mp h2), ite_eq_right h3', add_zero]
        have : List.find? (fun I : Pool => decide (I.α < v ∧ v < I.β)) [⟨y₀, β, h⟩] = none := by
          simp only [List.find?_eq_none, List.mem_singleton, forall_eq, decide_eq_true_eq]
          exact h3'
        simp only [this]
  · rw [dite_eq_right h1, ite_eq_right h1, alloc_SPA, add_zero]
    by_cases h2 : v < r
    · rw [ite_eq_left h2, ite_eq_right (not_le.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_left (not_lt.mp h2)]

/-- The lottery which adds a pool to `SPA(H)`. -/
noncomputable def poolL (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (y₀ β : ℝ) (h : y₀ < β)
    (hβ : β ≤ 1) : Lottery := κ.map (poolMap y₀ β h hβ)

lemma poolL_res (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) (v : ℝ) :
    (poolL κ y₀ β h hβ : Measure HierarchicalMech).real {mech | mech.r ≤ v} = resCDF κ v := by
  have hm : MeasurableSet {mech : HierarchicalMech | mech.r ≤ v} :=
    measurableSet_le measurable_r measurable_const
  unfold poolL resCDF
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_poolMap y₀ β h hβ) hm]
  congr 1
  ext r
  simp only [mem_preimage, mem_ofPred_eq, poolMap_r]

lemma drive_pool (y₀ β : ℝ) (h : y₀ < β) (hβ : β ≤ 1) {v : ℝ} (hv : v ≤ 1) :
    drive M κ (poolL κ y₀ β h hβ) v =
      if y₀ < v ∧ v < β then
        resCDF κ y₀ * (poolAvg M.n (M.A y₀) (M.A β) - M.A v ^ (M.n - 1)) else 0 := by
  unfold drive lAlloc poolL
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_poolMap y₀ β h hβ).aemeasurable
    (measurable_alloc_mech M (A_mono M) hv).aestronglyMeasurable]
  set c := if y₀ < v ∧ v < β then poolAvg M.n (M.A y₀) (M.A β) - M.A v ^ (M.n - 1) else 0 with hc
  have e : ∀ r : Icc (0 : ℝ) 1, alloc M (poolMap y₀ β h hβ r) M.A v =
      ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v}).indicator (fun _ => M.A v ^ (M.n - 1)) r +
        ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ y₀}).indicator (fun _ => c) r := fun r => by
    rw [alloc_poolMap]; simp only [indicator, mem_ofPred_eq, hc]
  simp_rw [e]
  rw [integral_add ((integrable_const _).indicator (measurableSet_res_le v))
    ((integrable_const _).indicator (measurableSet_res_le y₀)),
    integral_indicator_const _ (measurableSet_res_le v),
    integral_indicator_const _ (measurableSet_res_le y₀), smul_eq_mul, smul_eq_mul]
  change resCDF κ v * _ + resCDF κ y₀ * c - _ = _
  rw [hc]; split_ifs <;> ring

lemma pow_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (N : ℕ) :
    y ^ N - x ^ N ≤ N * (y - x) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ k ≤ 1 := pow_le_one₀ (hx.trans hxy) hy
    have h2 : 0 ≤ y ^ k := pow_nonneg (hx.trans hxy) k
    have h3 : x ≤ 1 := hxy.trans hy
    have h4 : 0 ≤ y ^ k - x ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
    have e : y ^ (k + 1) - x ^ (k + 1) = y ^ k * (y - x) + x * (y ^ k - x ^ k) := by ring
    rw [e]; push_cast
    have h5 : y ^ k * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h6 : x * (y ^ k - x ^ k) ≤ y ^ k - x ^ k := mul_le_of_le_one_left h4 h3
    linarith

/-- The pool average exceeds the winning probability at its lower end by a multiple of its
length. -/
lemma poolAvg_gap {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 / 2 ≤ y) :
    x ^ (n - 1) + (1 / 2 : ℝ) ^ (n - 1 - 1) * (y - x) / n ≤ poolAvg n x y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy0 : 0 ≤ y := hx.trans hxy
  rw [poolAvg_eq_sum n (by omega), le_div_iff₀ hn0]
  have h1 := pow_gap (N := n - 1) (by omega) hx hxy hy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  rw [Finset.sum_range_succ']
  have h2 : (k : ℝ) * x ^ k ≤ ∑ i ∈ Finset.range k, x ^ (i + 1) * y ^ (k - (i + 1)) := by
    have h3 := Finset.card_nsmul_le_sum (Finset.range k)
      (fun i => x ^ (i + 1) * y ^ (k - (i + 1))) (x ^ k) (fun i hi => by
        rw [Finset.mem_range] at hi
        calc x ^ k = x ^ (i + 1) * x ^ (k - (i + 1)) := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (pow_nonneg hx _))
    rwa [Finset.card_range, nsmul_eq_mul] at h3
  simp only [pow_zero, one_mul, Nat.sub_zero]
  have e : (x ^ k + (1 / 2 : ℝ) ^ (k - 1) * (y - x) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
      (k : ℝ) * x ^ k + x ^ k + (1 / 2 : ℝ) ^ (k - 1) * (y - x) := by
    push_cast; field_simp
  rw [e]; linarith

/-- Constant in the gain from a narrow pool. -/
noncomputable def cPool (M : Market) : ℝ := (1 / 2 : ℝ) ^ (M.n - 1 - 1) / (2 * M.n)

lemma cPool_pos : 0 < cPool M := by
  have := M.n_pos_real
  unfold cPool; positivity

/-- First-order condition for a narrow pool around an atom at `y`. -/
lemma pool_condition (heq : IsEquilibrium M (fun _ => randSPA κ)) {B : ℝ}
    (hB : ∀ v ∈ Icc (0 : ℝ) 1, |virt M v| ≤ B) {y y₀ β : ℝ} (hay : M.a ≤ y₀) (hy₀ : y₀ ≤ y)
    (hyβ : y < β) (hβ : β ≤ 1) (hH : 0 < resCDF κ y₀) (hLow : Low M κ → M.a < y)
    (hcase : y₀ < y ∨ ∀ v < y, resCDF κ v = 0)
    (hsmall : ((M.n : ℝ) - 1) * (M.A y - M.A y₀) ≤ cPool M * (M.A β - M.A y₀)) :
    y * M.A y ^ (M.n - 1) * (resCDF κ y₀ * cPool M / (4 * ((M.n : ℝ) - 1))) *
        (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} ≤
      ((M.n : ℝ) - 1) / (1 / 2 : ℝ) ^ (M.n - 2) *
        (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | (r : ℝ) ≠ y ∧ y₀ ≤ r ∧ (r : ℝ) ≤ β} +
      ((M.n : ℝ) - 1) * B * (β - y₀) := by
  have hn1 := M.n_sub_one_pos_real
  have hn0 := M.n_pos_real
  have hm := M.m_pos_real
  have ha0 := M.ha0
  have ha1 := M.ha1
  have hy₀β : y₀ < β := hy₀.trans_lt hyβ
  have hy1 : y < 1 := hyβ.trans_le hβ
  have hc := cPool_pos (M := M)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  set c := poolAvg M.n (M.A y₀) (M.A β) with hcdef
  set Δ := M.A β - M.A y₀ with hΔ
  have hx := M.A_mem_Icc (hy₀β.le.trans hβ)
  have hw := M.A_mem_Icc hβ
  have hΔpos : 0 < Δ := sub_pos.mpr (M.A_strictMonoOn ⟨hay, hy₀β.le.trans hβ⟩
    ⟨hay.trans hy₀β.le, hβ⟩ hy₀β)
  have hxw : M.A y₀ ≤ M.A β := by linarith
  obtain ⟨hc1, hc2⟩ := vs_poolAvg_bounds M.hn hx.1 hxw
  have hpw := pow_sub_le hx.1 hxw hw.2 (M.n - 1)
  rw [cast_n_sub_one] at hpw
  -- bounds on the drive
  have hDabs : ∀ v ∈ Icc y₀ β, |c - M.A v ^ (M.n - 1)| ≤ ((M.n : ℝ) - 1) * Δ := fun v hv => by
    have h1 : M.A y₀ ^ (M.n - 1) ≤ M.A v ^ (M.n - 1) := pow_le_pow_left₀ hx.1
      (A_mono M (hy₀β.le.trans hβ) (hv.2.trans hβ) hv.1) _
    have h2 : M.A v ^ (M.n - 1) ≤ M.A β ^ (M.n - 1) := pow_le_pow_left₀
      (M.A_mem_Icc (hv.2.trans hβ)).1 (A_mono M (hv.2.trans hβ) hβ hv.2) _
    rw [abs_le]; constructor <;> linarith
  have hgap : cPool M * Δ ≤ c - M.A y ^ (M.n - 1) := by
    have h1 := poolAvg_gap M.hn hx.1 hxw (A_ge_half M hβ)
    have h2 := pow_sub_le hx.1 (A_mono M (hy₀β.le.trans hβ) hy1.le hy₀) (M.A_mem_Icc hy1.le).2
      (M.n - 1)
    rw [cast_n_sub_one] at h2
    have e : (1 / 2 : ℝ) ^ (M.n - 1 - 1) * Δ / M.n = 2 * (cPool M * Δ) := by
      unfold cPool; field_simp
    rw [e] at h1
    linarith
  set lam := poolL κ y₀ β hy₀β hβ with hlam
  set k₀ : ℝ := (1 / 2 : ℝ) ^ (M.n - 2) with hk₀
  have hk₀pos : 0 < k₀ := by positivity
  set z₁ : ℝ := ((M.n : ℝ) - 1) * Δ / k₀ with hz₁
  have hz₁0 : 0 ≤ z₁ := by positivity
  set zy : ℝ := resCDF κ y₀ * (cPool M * Δ) / (4 * ((M.n : ℝ) - 1)) with hzy
  have hzy0 : 0 < zy := by positivity
  have hDlow : ∀ v ≤ 1, -z₁ * (rateK M v * resCDF κ v) ≤ drive M κ lam v := by
    intro v hv
    have hK := rateK_ge M hv
    have hHv := resCDF_nonneg κ v
    have h0 : 0 ≤ z₁ * (rateK M v * resCDF κ v) :=
      mul_nonneg hz₁0 (mul_nonneg (rateK_pos M hv).le hHv)
    rw [drive_pool _ _ _ _ hv]
    split_ifs with h
    · have h1 := (abs_le.mp (hDabs v ⟨h.1.le, h.2.le⟩)).1
      have h2 : resCDF κ y₀ ≤ resCDF κ v := resCDF_mono κ h.1.le
      have h3 : ((M.n : ℝ) - 1) * Δ * resCDF κ v ≤ z₁ * (rateK M v * resCDF κ v) := by
        have e : ((M.n : ℝ) - 1) * Δ * resCDF κ v = z₁ * (k₀ * resCDF κ v) := by
          rw [hz₁]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hHv) hz₁0
      have h4 : resCDF κ y₀ * (-(((M.n : ℝ) - 1) * Δ)) ≤
          resCDF κ y₀ * (c - M.A v ^ (M.n - 1)) := mul_le_mul_of_nonneg_left h1 hH.le
      have h5 : resCDF κ y₀ * (((M.n : ℝ) - 1) * Δ) ≤ resCDF κ v * (((M.n : ℝ) - 1) * Δ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    · linarith
  -- the response at the atom
  have hnear : ∀ ε > 0, ∀ l : Filter ℝ, l ≤ 𝓝 y → (∀ᶠ v in l, y₀ < v ∧ v < β) →
      ∀ᶠ v in l, (zy - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v := by
    intro ε hε l hl hev
    have hA := (A_continuousAt M hy1).mono_left hl
    have ht : Tendsto (fun v => resCDF κ y₀ * (c - M.A v ^ (M.n - 1))) l
        (𝓝 (resCDF κ y₀ * (c - M.A y ^ (M.n - 1)))) :=
      (tendsto_const_nhds.sub (Tendsto.pow hA _)).const_mul _
    have hlt : zy * (2 * ((M.n : ℝ) - 1)) < resCDF κ y₀ * (c - M.A y ^ (M.n - 1)) := by
      have e : zy * (2 * ((M.n : ℝ) - 1)) = resCDF κ y₀ * (cPool M * Δ) / 2 := by
        rw [hzy]; field_simp; ring
      have h1 : resCDF κ y₀ * (cPool M * Δ) ≤ resCDF κ y₀ * (c - M.A y ^ (M.n - 1)) :=
        mul_le_mul_of_nonneg_left hgap hH.le
      have h2 : 0 < resCDF κ y₀ * (cPool M * Δ) := by positivity
      rw [e]; linarith
    filter_upwards [ht.eventually (lt_mem_nhds hlt), hev] with v hv hv'
    have hv1 : v ≤ 1 := hv'.2.le.trans hβ
    rw [drive_pool _ _ _ _ hv1, ite_eq_left hv']
    have hKH0 : 0 ≤ rateK M v * resCDF κ v := mul_nonneg (rateK_pos M hv1).le (resCDF_nonneg κ v)
    have hKH : rateK M v * resCDF κ v ≤ 2 * ((M.n : ℝ) - 1) :=
      (mul_le_of_le_one_right (rateK_pos M hv1).le (resCDF_le_one κ v)).trans (Resp.rateK_le hv1)
    have h1 : zy * (rateK M v * resCDF κ v) ≤ zy * (2 * ((M.n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hKH hzy0.le
    have h2 : 0 ≤ ε * (rateK M v * resCDF κ v) := mul_nonneg hε.le hKH0
    linarith
  obtain ⟨R, hR⟩ := exists_resp M κ lam (Or.inr ⟨1, le_rfl, fun v _ => by
    rw [hlam, poolL_res, one_mul]⟩)
  set S : Set (Icc (0 : ℝ) 1) := {r | (r : ℝ) ≠ y ∧ y₀ ≤ r ∧ (r : ℝ) ≤ β} with hS
  have hYm : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  have hSm : MeasurableSet S := hYm.compl.inter
    ((measurableSet_le measurable_const measurable_subtype_coe).inter (measurableSet_res_le β))
  let z : Icc (0 : ℝ) 1 → ℝ := fun r =>
    ({r : Icc (0 : ℝ) 1 | (r : ℝ) = y}).indicator (fun _ => zy) r + S.indicator (fun _ => -z₁) r
  have hzm : Measurable z := (measurable_const.indicator hYm).add (measurable_const.indicator hSm)
  have hzb : ∀ r, |z r| ≤ zy + z₁ := fun r => by
    simp only [z, indicator]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hDa : ∫ t in (0 : ℝ)..M.a, drive M κ lam t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le ha0] at ht
    simp only
    rw [drive_pool _ _ _ _ (ht.2.trans ha1.le), ite_eq_right]
    exact fun h => by linarith [h.1, ht.2]
  have key := R.first_order heq hzm hzb (by
    filter_upwards [ae_resCDF_pos κ] with r hr
    have hr1 := r.2.2
    by_cases hry : (r : ℝ) = y
    · have hzr : z r = zy := by simp [z, hS, hry]
      rw [hzr, hry]
      have hHy : 0 < resCDF κ y := by rwa [hry] at hr
      refine R.u_lower_lim (hay.trans hy₀) hy1 hHy (fun ε hε => ?_) ?_
      · refine hnear ε hε _ nhdsWithin_le_nhds ?_
        filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hyβ).filter_mono nhdsWithin_le_nhds]
          with v hv hv'
        exact ⟨hy₀.trans_lt hv, hv'⟩
      · rcases hR y (hay.trans hy₀) hLow with h | ⟨v₀, hv₀, hHv₀⟩
        · exact Or.inl h
        · refine Or.inr ⟨v₀, hv₀, hHv₀, fun ε hε => ?_⟩
          rcases hcase with h | h
          · refine hnear ε hε _ nhdsWithin_le_nhds ?_
            filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds h).filter_mono nhdsWithin_le_nhds]
              with v hv hv'
            exact ⟨hv', lt_trans hv hyβ⟩
          · rw [h v₀ hv₀.2] at hHv₀; exact absurd hHv₀ (lt_irrefl _)
    · -- elsewhere
      have hzr : z r ≤ 0 := by
        simp only [z, indicator, mem_ofPred_eq, hry, ite_false, zero_add]
        split_ifs <;> linarith
      have mono : ∀ z' : ℝ, z r ≤ z' → (∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1)
          (P : Pert M κ lam δ), 0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ → (z' - ε) * δ ≤ P.u r) →
          ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) →
            (δ : ℝ) ≤ δ₀ → (z r - ε) * δ ≤ P.u r := by
        intro z' hz' h ε hε
        obtain ⟨δ₀, h0, h1⟩ := h ε hε
        exact ⟨δ₀, h0, fun δ P h2 h3 => (mul_le_mul_of_nonneg_right (by linarith) h2.le).trans
          (h1 δ P h2 h3)⟩
      rcases hr1.eq_or_lt with hr1' | hr1'
      · refine mono 0 hzr ?_
        rw [hr1']; exact Resp.u_lower_one
      by_cases hra : (r : ℝ) ≤ M.a ∧ Low M κ
      · refine mono 0 hzr ?_
        have h4 := R.u_lower_low hra.2.I_pos hra.1
        rwa [hDa, zero_div] at h4
      · have har : M.a ≤ (r : ℝ) := by
          by_contra hcon
          push Not at hcon
          have hnl : ¬ Low M κ := fun h => hra ⟨hcon.le, h⟩
          rw [resCDF_zero_of_not_low hnl hcon] at hr
          exact lt_irrefl _ hr
        have hlr : Low M κ → M.a < r := fun h => not_le.mp fun h' => hra ⟨h', h⟩
        by_cases hrS : r ∈ S
        · have hzr' : z r = -z₁ := by
            simp only [z, indicator, mem_ofPred_eq, hry, ite_false, zero_add, hrS, ite_true]
          rw [hzr']
          have hev : ∀ ε > 0, ∀ l : Filter ℝ, l ≤ 𝓝 (r : ℝ) →
              ∀ᶠ v in l, (-z₁ - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v := by
            intro ε hε l hl
            filter_upwards [hl (gt_mem_nhds hr1')] with v hv
            have hv1 : v ≤ 1 := le_of_lt hv
            have h1 := hDlow v hv1
            have h2 : 0 ≤ ε * (rateK M v * resCDF κ v) :=
              mul_nonneg hε.le (mul_nonneg (rateK_pos M hv1).le (resCDF_nonneg κ v))
            linarith
          refine R.u_lower_lim har hr1' hr (fun ε hε => hev ε hε _ nhdsWithin_le_nhds) ?_
          rcases hR r har hlr with h | ⟨v₀, hv₀, hHv₀⟩
          · exact Or.inl h
          · exact Or.inr ⟨v₀, hv₀, hHv₀, fun ε hε => hev ε hε _ nhdsWithin_le_nhds⟩
        · refine mono 0 hzr ?_
          have hout : (r : ℝ) < y₀ ∨ β < (r : ℝ) := by
            by_contra hcon
            push Not at hcon
            exact hrS ⟨hry, hcon.1, hcon.2⟩
          have hev : ∀ ε > 0, ∀ l : Filter ℝ, l ≤ 𝓝 (r : ℝ) →
              ∀ᶠ v in l, ((0 : ℝ) - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v := by
            intro ε hε l hl
            have h3 : ∀ᶠ v in 𝓝 (r : ℝ), ¬ (y₀ < v ∧ v < β) := by
              rcases hout with h | h
              · exact (gt_mem_nhds h).mono fun v hv h' => lt_asymm hv h'.1
              · exact (lt_mem_nhds h).mono fun v hv h' => lt_asymm hv h'.2
            filter_upwards [hl (gt_mem_nhds hr1'), hl h3] with v hv hv'
            have hv1 : v ≤ 1 := le_of_lt hv
            rw [drive_pool _ _ _ _ hv1, ite_eq_right hv']
            have h2 : 0 ≤ ε * (rateK M v * resCDF κ v) :=
              mul_nonneg hε.le (mul_nonneg (rateK_pos M hv1).le (resCDF_nonneg κ v))
            linarith
          refine R.u_lower_lim har hr1' hr (fun ε hε => hev ε hε _ nhdsWithin_le_nhds) ?_
          rcases hR r har hlr with h | ⟨v₀, hv₀, hHv₀⟩
          · exact Or.inl h
          · exact Or.inr ⟨v₀, hv₀, hHv₀, fun ε hε => hev ε hε _ nhdsWithin_le_nhds⟩)
  -- evaluate the two terms
  set μ := (κ : Measure (Icc (0 : ℝ) 1)) with hμ
  have h1 : y * M.A y ^ (M.n - 1) * zy * μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} -
      z₁ * μ.real S ≤ ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * z r ∂μ := by
    have e1 : ∫ r : Icc (0 : ℝ) 1, (({r : Icc (0 : ℝ) 1 | (r : ℝ) = y}).indicator
        (fun _ => y * M.A y ^ (M.n - 1) * zy) r + S.indicator (fun _ => -z₁) r) ∂μ =
        y * M.A y ^ (M.n - 1) * zy * μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} - z₁ * μ.real S := by
      rw [integral_add ((integrable_const _).indicator hYm) ((integrable_const _).indicator hSm),
        integral_indicator_const _ hYm, integral_indicator_const _ hSm, smul_eq_mul, smul_eq_mul]
      ring
    rw [← e1]
    have hw01 : ∀ r : Icc (0 : ℝ) 1, 0 ≤ (r : ℝ) * M.A r ^ (M.n - 1) ∧
        (r : ℝ) * M.A r ^ (M.n - 1) ≤ 1 := fun r => by
      have hA := M.A_mem_Icc r.2.2
      exact ⟨mul_nonneg r.2.1 (pow_nonneg hA.1 _),
        (mul_le_of_le_one_left (pow_nonneg hA.1 _) r.2.2).trans (pow_le_one₀ hA.1 hA.2)⟩
    refine integral_mono (((integrable_const _).indicator hYm).add
      ((integrable_const _).indicator hSm)) ?_ fun r => ?_
    · refine Integrable.of_bound ((measurable_subtype_coe.mul (A_sub_measurable.pow_const _)).mul
        hzm).aestronglyMeasurable (zy + z₁) (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw01 r).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 r).2).trans (hzb r)
    · simp only [z]
      by_cases hry : (r : ℝ) = y
      · have hrS : r ∉ S := fun h => h.1 hry
        have hrY : r ∈ {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} := hry
        simp only [indicator_of_mem hrY, indicator_of_notMem hrS, add_zero]
        rw [hry]
      · have hrY : r ∉ {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} := hry
        simp only [indicator_of_notMem hrY, zero_add]
        by_cases hrS : r ∈ S
        · rw [indicator_of_mem hrS]; nlinarith [(hw01 r).1, (hw01 r).2]
        · rw [indicator_of_notMem hrS, mul_zero]
  have h2 : |∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v| ≤
      ((M.n : ℝ) - 1) * Δ * B * (β - y₀) := by
    have hy₀1 : y₀ ≤ 1 := hy₀β.le.trans hβ
    have hy₀0 : 0 ≤ y₀ := ha0.trans hay
    have hi : ∀ x ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun v => drive M κ lam v * virt M v) volume x w := fun x hx w hw =>
      (ii_bdd_mul (drive_intervalIntegrable M κ _ zero_le_one le_rfl)
        (fun v hv => Resp.abs_drive_le hv.2) (virt_intervalIntegrable M zero_le_one le_rfl)).mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hw)
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have m2 : y₀ ∈ Icc (0 : ℝ) 1 := ⟨hy₀0, hy₀1⟩
    have m3 : β ∈ Icc (0 : ℝ) 1 := ⟨hy₀0.trans hy₀β.le, hβ⟩
    have hz1 : ∫ v in (0 : ℝ)..y₀, drive M κ lam v * virt M v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le hy₀0] at ht
      simp only
      rw [drive_pool _ _ _ _ (ht.2.trans hy₀1), ite_eq_right (fun h => by linarith [h.1, ht.2]), zero_mul]
    have hz2 : ∫ v in β..1, drive M κ lam v * virt M v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le hβ] at ht
      simp only
      rw [drive_pool _ _ _ _ ht.2, ite_eq_right (fun h => by linarith [h.2, ht.1]), zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 m0 y₀ m2) (hi y₀ m2 1 m1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi y₀ m2 β m3) (hi β m3 1 m1), hz1, hz2,
      zero_add, add_zero]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₀) (b := β)
      (C := ((M.n : ℝ) - 1) * Δ * B) (f := fun v => drive M κ lam v * virt M v) (fun t ht => by
        rw [uIoc_of_le hy₀β.le] at ht
        have ht1 : t ≤ 1 := ht.2.trans hβ
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (hB t ⟨hy₀0.trans ht.1.le, ht1⟩) (abs_nonneg _) (by positivity)
        rw [drive_pool _ _ _ _ ht1]
        split_ifs with h
        · rw [abs_mul, abs_of_pos hH]
          exact (mul_le_of_le_one_left (abs_nonneg _) (resCDF_le_one κ _)).trans
            (hDabs t ⟨ht.1.le, ht.2⟩)
        · rw [abs_zero]; positivity)
    rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy₀β)] at this
  have h3 : -(((M.n : ℝ) - 1) * Δ * B * (β - y₀)) ≤
      (1 / M.m) * ∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v := by
    have h4 : 1 / (M.m : ℝ) ≤ 1 := (one_div_m_le_half M).trans (by norm_num)
    have h5 : 0 ≤ ((M.n : ℝ) - 1) * Δ * B * (β - y₀) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hy₀β.le)
    have h6 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 (by positivity : 0 ≤ 1 / (M.m : ℝ))
    have h7 : 1 / (M.m : ℝ) * (((M.n : ℝ) - 1) * Δ * B * (β - y₀)) ≤
        ((M.n : ℝ) - 1) * Δ * B * (β - y₀) := mul_le_of_le_one_left h5 h4
    linarith
  have h8 : Δ * (y * M.A y ^ (M.n - 1) * (resCDF κ y₀ * cPool M / (4 * ((M.n : ℝ) - 1))) *
      μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y}) ≤
      Δ * (((M.n : ℝ) - 1) / k₀ * μ.real S + ((M.n : ℝ) - 1) * B * (β - y₀)) := by
    have e1 : Δ * (y * M.A y ^ (M.n - 1) * (resCDF κ y₀ * cPool M / (4 * ((M.n : ℝ) - 1))) *
        μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y}) =
        y * M.A y ^ (M.n - 1) * zy * μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} := by
      rw [hzy]; ring
    have e2 : Δ * (((M.n : ℝ) - 1) / k₀ * μ.real S + ((M.n : ℝ) - 1) * B * (β - y₀)) =
        z₁ * μ.real S + ((M.n : ℝ) - 1) * Δ * B * (β - y₀) := by
      rw [hz₁]; ring
    rw [e1, e2]; linarith
  exact le_of_mul_le_mul_left h8 hΔpos

/-- **No atoms.** -/
theorem no_atom (heq : IsEquilibrium M (fun _ => randSPA κ)) {y : ℝ} (hay : M.a ≤ y) (hy1 : y < 1)
    (hy0 : 0 < y) (hLow : Low M κ → M.a < y) :
    (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} = 0 := by
  by_contra hne
  set μ := (κ : Measure (Icc (0 : ℝ) 1)) with hμ
  have hp : 0 < μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm hne)
  obtain ⟨B, hB0, hB⟩ := virt_bd M
  have hn1 := M.n_sub_one_pos_real
  have hc := cPool_pos (M := M)
  have hHy : 0 < resCDF κ y := hp.trans_le (measureReal_mono fun r hr => le_of_eq hr)
  -- nearby pools
  obtain ⟨h, hh, hpools⟩ : ∃ h > 0, ∀ η > 0, ∃ y₀ β, M.a ≤ y₀ ∧ y₀ ≤ y ∧ y < β ∧ β ≤ 1 ∧
      y - η ≤ y₀ ∧ β ≤ y + η ∧ h ≤ resCDF κ y₀ ∧ (y₀ < y ∨ ∀ v < y, resCDF κ v = 0) ∧
      ((M.n : ℝ) - 1) * (M.A y - M.A y₀) ≤ cPool M * (M.A β - M.A y₀) := by
    by_cases hall : ∀ v < y, resCDF κ v = 0
    · refine ⟨resCDF κ y, hHy, fun η hη => ⟨y, min 1 (y + η), hay, le_rfl,
        lt_min hy1 (by linarith), min_le_left _ _, by linarith, min_le_right _ _, le_rfl,
        Or.inr hall, ?_⟩⟩
      have hlt : y < min 1 (y + η) := lt_min hy1 (by linarith)
      have := M.A_strictMonoOn ⟨hay, hy1.le⟩ ⟨hay.trans hlt.le, min_le_left _ _⟩ hlt
      rw [sub_self, mul_zero]
      exact mul_nonneg hc.le (by linarith)
    · push Not at hall
      obtain ⟨v₁, hv₁, hHv₁⟩ := hall
      have hHv₁' : 0 < resCDF κ v₁ := lt_of_le_of_ne (resCDF_nonneg κ _) (Ne.symm hHv₁)
      have hay' : M.a < y := by
        by_cases hL : Low M κ
        · exact hLow hL
        · refine lt_of_le_of_ne hay fun e => hHv₁ (resCDF_zero_of_not_low hL (by rwa [e]))
      refine ⟨resCDF κ v₁, hHv₁', fun η hη => ?_⟩
      set β := min 1 (y + η) with hβ
      have hlt : y < β := lt_min hy1 (by linarith)
      have hAβ := M.A_strictMonoOn ⟨hay, hy1.le⟩ ⟨hay.trans hlt.le, min_le_left _ _⟩ hlt
      have hAc := A_continuousAt M hy1
      have ht : Tendsto (fun x => ((M.n : ℝ) - 1) * (M.A y - M.A x)) (𝓝[<] y) (𝓝 0) := by
        have : Tendsto (fun x => ((M.n : ℝ) - 1) * (M.A y - M.A x)) (𝓝[<] y)
            (𝓝 (((M.n : ℝ) - 1) * (M.A y - M.A y))) :=
          (tendsto_const_nhds.sub (hAc.mono_left nhdsWithin_le_nhds)).const_mul _
        simpa using this
      have hpos : 0 < cPool M * (M.A β - M.A y) := mul_pos hc (by linarith)
      have hev : ∀ᶠ x in 𝓝[<] y, x < y ∧ max (max v₁ M.a) (y - η) < x ∧
          ((M.n : ℝ) - 1) * (M.A y - M.A x) < cPool M * (M.A β - M.A y) := by
        filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (max_lt (max_lt hv₁ hay')
          (by linarith : y - η < y))).filter_mono nhdsWithin_le_nhds,
          ht.eventually (gt_mem_nhds hpos)] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨y₀, h1, h2, h3⟩ := hev.exists
      have h4 : v₁ < y₀ := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h2)
      have h5 : M.a < y₀ := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt h2)
      have h6 : y - η < y₀ := (le_max_right _ _).trans_lt h2
      refine ⟨y₀, β, h5.le, h1.le, hlt, min_le_left _ _, h6.le, min_le_right _ _,
        resCDF_mono κ h4.le, Or.inl h1, h3.le.trans ?_⟩
      have := A_mono M (h1.le.trans hy1.le) hy1.le h1.le
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  -- shrink the pools
  set K₁ : ℝ := y * M.A y ^ (M.n - 1) * (h * cPool M / (4 * ((M.n : ℝ) - 1))) *
    μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} with hK₁
  have hK₁pos : 0 < K₁ := by
    have := pow_pos (M.A_pos hy1.le) (M.n - 1)
    positivity
  set K₂ : ℝ := ((M.n : ℝ) - 1) / (1 / 2 : ℝ) ^ (M.n - 2) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  let T : ℕ → Set (Icc (0 : ℝ) 1) := fun j => {r | (r : ℝ) ≠ y ∧ |(r : ℝ) - y| ≤ 1 / ((j : ℝ) + 1)}
  have hTm : ∀ j, MeasurableSet (T j) := fun j =>
    (measurableSet_eq_fun measurable_subtype_coe measurable_const).compl.inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_subtype_coe.sub measurable_const))
        measurable_const)
  have hTanti : Antitone T := fun i j hij r hr => ⟨hr.1, hr.2.trans
    (one_div_le_one_div_of_le (by positivity) (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                                                  linarith))⟩
  have hTempty : ⋂ j, T j = ∅ := by
    ext r
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hry : (r : ℝ) = y
    · exact ⟨0, fun h => h.1 hry⟩
    · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hry))
      exact ⟨j, fun h => absurd h.2 (not_le.mpr hj)⟩
  have hTlim : Tendsto (fun j => μ.real (T j)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hTm j).nullMeasurableSet) hTanti
      ⟨0, by finiteness⟩
    rw [hTempty, measure_empty] at h1
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [measureReal_def, Function.comp_def] using this
  have hlim : Tendsto (fun j : ℕ => K₂ * μ.real (T j) +
      ((M.n : ℝ) - 1) * B * (2 * (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (hTlim.const_mul K₂).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul 2).const_mul
        (((M.n : ℝ) - 1) * B))
    simpa using this
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hK₁pos)).exists
  obtain ⟨y₀, β, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpools (1 / ((j : ℝ) + 1)) (by positivity)
  have hcond := pool_condition heq hB h1 h2 h3 h4 (hh.trans_le h7) hLow h8 h9
  have h10 : K₁ ≤ y * M.A y ^ (M.n - 1) * (resCDF κ y₀ * cPool M / (4 * ((M.n : ℝ) - 1))) *
      μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} := by
    have hA0 := (M.A_pos hy1.le).le
    rw [hK₁]; gcongr
  have h11 : μ.real {r : Icc (0 : ℝ) 1 | (r : ℝ) ≠ y ∧ y₀ ≤ r ∧ (r : ℝ) ≤ β} ≤ μ.real (T j) :=
    measureReal_mono fun r hr => ⟨hr.1, by rw [abs_le]; constructor <;> linarith [hr.2.1, hr.2.2]⟩
  have h12 := mul_le_mul_of_nonneg_left h11 hK₂0
  have h13 : ((M.n : ℝ) - 1) * B * (β - y₀) ≤ ((M.n : ℝ) - 1) * B * (2 * (1 / ((j : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem noAtoms (heq : IsEquilibrium M (fun _ => randSPA κ)) : NoAtoms M κ := by
  have conv : ∀ y : Icc (0 : ℝ) 1,
      (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} = 0 →
      (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0 := fun y h => by
    have e : {r : Icc (0 : ℝ) 1 | (r : ℝ) = y} = {y} := by ext r; simp [Subtype.ext_iff]
    rw [e] at h
    exact (measureReal_eq_zero_iff (by finiteness)).mp h
  refine ⟨fun y h1 h2 => conv y (no_atom heq h1.le h2 (M.ha0.trans_lt h1) fun _ => h1), ?_⟩
  by_cases hL : Low M κ
  · exact Or.inl hL
  rcases M.ha0.eq_or_lt with h0 | h0
  · exact Or.inr (Or.inl h0.symm)
  · refine Or.inr (Or.inr fun y hy => conv y ?_)
    exact no_atom heq hy.ge (hy ▸ M.ha1) (hy ▸ h0) fun h => absurd h hL

end CompetingLotteries
