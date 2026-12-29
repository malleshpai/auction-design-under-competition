import CompetingLotteries.Lottery

/-!
# Proposition 1: a sequentially rational visit strategy exists after every profile of lotteries

The proof follows the existence proof for deterministic profiles in
`AuctionCompetition.FixedPointExistence`: Nash equilibria of finite population games on finer and
finer partitions of the type space, followed by a compactness argument. The only property of the
mechanisms it uses is that the interim winning probability is Lipschitz in the effective
distribution uniformly over mechanisms, which is inherited by lotteries.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition Classical

open private effDist_lipschitzOn binPt binPt_zero binPt_top binPt_mono binPt_ge_a binPt_le_one
  piecewiseStrat piecewiseStrat_eq_on_bin integral_split_bins abs_effDist_piecewiseStrat_sub_le
  continuousOn_sup'_finset intervalIntegrable_sum_finset tendsto_sum_finset
  exists_unif_limit_visitStrategy from AuctionCompetition.FixedPointExistence

lemma lSurplus_lipschitzOn (M : Market) (mech : Lottery)
    {Fj : ℝ → ℝ} (hmono : MonotoneOn Fj (Iic 1)) (hFj : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1) :
    LipschitzOnWith 1 (lSurplus M mech Fj) (Iic 1) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_lSurplus_sub_le M mech Fj hmono (fun v hv => (hFj v hv).1)
      (fun v hv => (hFj v hv).2) hy hx

private lemma abs_lSurplus_sub_le' (M : Market) (mech : Lottery) {Fj : ℝ → ℝ}
    (hmono : MonotoneOn Fj (Iic 1)) (hFj : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (hu : u ≤ 1) (hv : v ≤ 1) : |lSurplus M mech Fj v - lSurplus M mech Fj u| ≤ |v - u| :=
  abs_lSurplus_sub_le M mech Fj hmono (fun v hv => (hFj v hv).1) (fun v hv => (hFj v hv).2) hu hv

/-- Integration-by-parts identity for visit-weighted surplus:
`∫_a^1 s_j(v) θ_j(v) f(v) dv = s_j(1) - s_j(a) F_j(a) - ∫_a^1 x_j(v) F_j(v) dv`. -/
lemma integral_lSurplus_mul_visit_eq (M : Market) (mech : Lottery)
    (θ : VisitStrategy M) (j : Fin M.m) :
    ∫ v in M.a..1, lSurplus M mech (effDist M θ j) v * (θ.θ j v * M.f v) =
      lSurplus M mech (effDist M θ j) 1 -
      lSurplus M mech (effDist M θ j) M.a * effDist M θ j M.a -
      ∫ v in M.a..1, lAlloc M mech (effDist M θ j) v * effDist M θ j v := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  let Fj := effDist M θ j
  let s := lSurplus M mech Fj
  have hFj_Icc : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨effDist_nonneg θ j hv, effDist_le_one θ j hv⟩
  have hsub_uIcc : uIcc M.a 1 ⊆ Iic 1 := by
    rw [uIcc_of_le M.ha1.le]; exact Icc_subset_Iic_self
  have hs_ac : AbsolutelyContinuousOnInterval s M.a 1 :=
    ((lSurplus_lipschitzOn M mech (vs_effDist_monotoneOn θ j) hFj_Icc).mono hsub_uIcc).absolutelyContinuousOnInterval
  have hF_ac : AbsolutelyContinuousOnInterval Fj M.a 1 :=
    ((effDist_lipschitzOn M θ j hBpos.le hB).mono hsub_uIcc).absolutelyContinuousOnInterval
  have hibp := hs_ac.integral_mul_deriv_eq_deriv_mul hF_ac
  -- Replace `deriv Fj v = θ_j(v) * f(v)` a.e. on `uIoc M.a 1`
  have hderivF_ae : ∀ᵐ v ∂volume, v ∈ uIoc M.a 1 → deriv Fj v = θ.θ j v * M.f v := by
    have hld := (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).ae_hasDerivAt_integral
    have hne1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by simp [ae_iff]
    filter_upwards [hld, hne1] with v hv hv1 hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    have hv_open : v ∈ Ioo M.a 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hv1⟩
    have h1 : HasDerivAt (fun x => Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t)
        (θ.θ j v * M.f v) v :=
      (hv (by rw [uIcc_of_le M.ha1.le]; exact Ioo_subset_Icc_self hv_open) M.a
        (by rw [uIcc_of_le M.ha1.le]; exact left_mem_Icc.mpr M.ha1.le)).const_add (Fj M.a)
    have hev : (fun x => Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t) =ᶠ[𝓝 v] Fj := by
      filter_upwards [isOpen_Ioo.mem_nhds hv_open] with x hx
      have hsub := effDist_sub θ j M.ha1.le hx.2.le
      change Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t = Fj x
      linarith
    exact (h1.congr_of_eventuallyEq hev.symm).deriv
  -- Replace `deriv s v = lAlloc M mech Fj v` a.e. on `uIoc M.a 1`
  have hderivs_ae : ∀ᵐ v ∂volume, v ∈ uIoc M.a 1 → deriv s v = lAlloc M mech Fj v := by
    have hint01 := lAlloc_intervalIntegrable M mech Fj (vs_effDist_monotoneOn θ j)
      (fun u hu => (hFj_Icc u hu).1) (fun u hu => (hFj_Icc u hu).2) (by linarith : (0 : ℝ) ≤ 1) le_rfl
    have hld := hint01.ae_hasDerivAt_integral
    filter_upwards [hld] with v hv hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    have hv01 : v ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨M.ha0.trans hmem.1.le, hmem.2⟩
    have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one
    exact (hv hv01 0 h0_mem).deriv
  have hLHS : ∫ v in M.a..1, s v * (θ.θ j v * M.f v) = ∫ v in M.a..1, s v * deriv Fj v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivF_ae] with v hv hmem
    rw [hv hmem]
  have hRHS : ∫ v in M.a..1, deriv s v * Fj v = ∫ v in M.a..1, lAlloc M mech Fj v * Fj v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivs_ae] with v hv hmem
    rw [hv hmem]
  rw [hLHS, hibp, hRHS]
  have hF1 : Fj 1 = 1 := vs_effDist_one θ j
  rw [hF1, mul_one]

private lemma exists_approx_sr_visit_lottery (M : Market) (mechs : Fin M.m → Lottery) (K : ℕ) :
    ∃ θ : VisitStrategy M,
      ∫ v in M.a..1,
        (Finset.univ.sup' Finset.univ_nonempty (fun j => lSurplus M (mechs j) (effDist M θ j) v) -
          ∑ j : Fin M.m, θ.θ j v * lSurplus M (mechs j) (effDist M θ j) v) * M.f v ≤
        2 * (1 - M.a) / ((K : ℝ) + 1) := by
  let d := M.m - 1
  have hm_eq : d + 1 = M.m := by have := M.hm; omega
  let em : Fin (d + 1) ≃ Fin M.m := finCongr hm_eq
  -- Transport `p ∈ prodSimplex (K + 1) d` to `VisitStrategy M`
  let stratOf : ∀ p : Fin (K + 1) → Fin (d + 1) → ℝ, VisitStrategy M := fun p =>
    if hp : p ∈ prodSimplex (K + 1) d then
      piecewiseStrat M K (fun k j => p k (em.symm j))
        (fun k j => (hp k).1 (em.symm j))
        (fun k => by rw [← Equiv.sum_comp em]; simpa using (hp k).2)
    else uniformVisit M
  -- Binwise average surplus payoff `u p k i`
  let u : (Fin (K + 1) → Fin (d + 1) → ℝ) → Fin (K + 1) → Fin (d + 1) → ℝ := fun p k i =>
    ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
      lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v
  -- Continuity of `u` on `prodSimplex (K + 1) d`
  have hu_cont : ContinuousOn u (prodSimplex (K + 1) d) := by
    refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun i => ?_
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hn1 : (0 : ℝ) < (M.n : ℝ) - 1 := M.n_sub_one_pos_real
    refine ⟨ε / ((M.n : ℝ) - 1), div_pos hε hn1, fun q hq hdist => ?_⟩
    rw [Real.dist_eq]
    have hδ : 0 ≤ dist q p := dist_nonneg
    have hcoord_diff : ∀ k' j, |q k' (em.symm j) - p k' (em.symm j)| ≤ dist q p := fun k' j => by
      have h1 : dist (q k') (p k') ≤ dist q p := dist_le_pi_dist q p k'
      have h2 : dist (q k' (em.symm j)) (p k' (em.symm j)) ≤ dist (q k') (p k') :=
        dist_le_pi_dist (q k') (p k') (em.symm j)
      rw [Real.dist_eq] at h2
      exact h2.trans h1
    have hF_diff : ∀ v ≤ 1, |effDist M (stratOf q) (em i) v - effDist M (stratOf p) (em i) v| ≤ dist q p := by
      intro v hv
      simp only [stratOf, hq, hp, ↓reduceDIte]
      exact abs_effDist_piecewiseStrat_sub_le M K _ _ _ _ _ _ hδ hcoord_diff (em i) hv
    have hs_diff : ∀ v ∈ Icc (binPt M K k.val) (binPt M K (k.val + 1)),
        |lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v -
          lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v| ≤ ((M.n : ℝ) - 1) * dist q p := by
      intro v hv
      have hv0 : 0 ≤ v := M.ha0.trans ((binPt_ge_a M K k.val).trans hv.1)
      have hv1 : v ≤ 1 := hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))
      exact abs_lSurplus_sub_lSurplus_le M (mechs (em i)) hδ
        (vs_effDist_monotoneOn (stratOf q) (em i))
        (vs_effDist_monotoneOn (stratOf p) (em i))
        (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
        (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
        hF_diff hv0 hv1
    have hle_bin : binPt M K k.val ≤ binPt M K (k.val + 1) := binPt_mono M K (Nat.le_succ _)
    have hsub_a1 : Icc (binPt M K k.val) (binPt M K (k.val + 1)) ⊆ Icc M.a 1 :=
      Icc_subset_Icc (binPt_ge_a M K k.val) (binPt_le_one M K (k.val + 1) (by omega))
    have hint_q : IntervalIntegrable
        (fun v => lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v)
        volume (binPt M K k.val) (binPt M K (k.val + 1)) := by
      have hsc := lSurplus_continuousOn M (mechs (em i)) (effDist M (stratOf q) (em i))
        (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)
      exact ((hsc.mono (hsub_a1.trans Icc_subset_Iic_self)).mul (M.hf_cont.mono hsub_a1)).intervalIntegrable_of_Icc hle_bin
    have hint_p : IntervalIntegrable
        (fun v => lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)
        volume (binPt M K k.val) (binPt M K (k.val + 1)) := by
      have hsc := lSurplus_continuousOn M (mechs (em i)) (effDist M (stratOf p) (em i))
        (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)
      exact ((hsc.mono (hsub_a1.trans Icc_subset_Iic_self)).mul (M.hf_cont.mono hsub_a1)).intervalIntegrable_of_Icc hle_bin
    dsimp only [u]
    rw [← intervalIntegral.integral_sub hint_q hint_p]
    have hbd : |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
          lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)| ≤
        ((M.n : ℝ) - 1) * dist q p := by
      calc |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              (lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)|
          ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              |lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v| :=
            intervalIntegral.abs_integral_le_integral_abs hle_bin
        _ ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              (((M.n : ℝ) - 1) * dist q p) * M.f v := by
            apply intervalIntegral.integral_mono_on hle_bin (hint_q.sub hint_p).abs
              ((M.f_intervalIntegrable (binPt_le_one M K k.val (by omega))
                (binPt_le_one M K (k.val + 1) (by omega))).const_mul _)
            intro v hv
            have hfac : lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v =
                (lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v -
                  lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v) * M.f v := by ring
            rw [hfac, abs_mul, abs_of_nonneg (M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))))]
            exact mul_le_mul_of_nonneg_right (hs_diff v hv)
              (M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))))
        _ = (((M.n : ℝ) - 1) * dist q p) * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
            rw [intervalIntegral.integral_const_mul,
                M.integral_f (binPt_le_one M K k.val (by omega)) (binPt_le_one M K (k.val + 1) (by omega))]
        _ ≤ (((M.n : ℝ) - 1) * dist q p) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn1.le hδ)
            have h1 := M.F_mem_Icc_Iic (binPt_le_one M K (k.val + 1) (by omega))
            have h2 := M.F_mem_Icc_Iic (binPt_le_one M K k.val (by omega))
            linarith [h1.2, h2.1]
        _ = ((M.n : ℝ) - 1) * dist q p := mul_one _
    calc |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
            (lSurplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
              lSurplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)|
        ≤ ((M.n : ℝ) - 1) * dist q p := hbd
      _ < ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) := mul_lt_mul_of_pos_left hdist hn1
      _ = ε := mul_div_cancel₀ ε hn1.ne'
  -- Apply `nash_prod_stdSimplex`!
  obtain ⟨p, hp_mem, hp_nash⟩ := nash_prod_stdSimplex (K + 1) d u hu_cont
  let θ := stratOf p
  have hθ_eq : θ = piecewiseStrat M K (fun k j => p k (em.symm j))
      (fun k j => (hp_mem k).1 (em.symm j))
      (fun k => by rw [← Equiv.sum_comp em]; simpa using (hp_mem k).2) := by
    simp [θ, stratOf, hp_mem]
  refine ⟨θ, ?_⟩
  let s : Fin M.m → ℝ → ℝ := fun j v => lSurplus M (mechs j) (effDist M θ j) v
  let S : ℝ → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty (fun j => s j v)
  have hs_cont : ∀ j, ContinuousOn (s j) (Icc M.a 1) := fun j =>
    (lSurplus_continuousOn M (mechs j) (effDist M θ j) (vs_effDist_monotoneOn θ j)
      (fun x hx => effDist_nonneg θ j hx) (fun x hx => effDist_le_one θ j hx)).mono Icc_subset_Iic_self
  have hS_cont : ContinuousOn S (Icc M.a 1) :=
    continuousOn_sup'_finset Finset.univ Finset.univ_nonempty s (fun j _ => hs_cont j)
  have hS_int : IntervalIntegrable (fun v => S v * M.f v) volume M.a 1 :=
    (hS_cont.mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
  have hθs_int : ∀ j, IntervalIntegrable (fun v => θ.θ j v * s j v * M.f v) volume M.a 1 := by
    intro j
    have hmul : (fun v => θ.θ j v * s j v * M.f v) = (fun v => (θ.θ j v * M.f v) * s j v) := by
      ext v; ring
    rw [hmul]
    exact (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
      (by rw [uIcc_of_le M.ha1.le]; exact hs_cont j)
  have hgap_int : IntervalIntegrable (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v)
      volume M.a 1 := by
    have hrew : (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v) =
        (fun v => S v * M.f v - ∑ j : Fin M.m, θ.θ j v * s j v * M.f v) := by
      ext v; rw [sub_mul, Finset.sum_mul]
    rw [hrew]
    exact hS_int.sub (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_int j)
  -- Split integral across the `K + 1` bins
  rw [integral_split_bins M K hgap_int]
  let h : ℝ := (1 - M.a) / ((K : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (by linarith [M.ha1]) (by positivity)
  have hbin_bound : ∀ k : Fin (K + 1),
      ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v ≤
      2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
    intro k
    have hle_bin : binPt M K k.val ≤ binPt M K (k.val + 1) := binPt_mono M K (Nat.le_succ _)
    have hsub_a1 : uIcc (binPt M K k.val) (binPt M K (k.val + 1)) ⊆ uIcc M.a 1 := by
      rw [uIcc_of_le hle_bin, uIcc_of_le M.ha1.le]
      exact Icc_subset_Icc (binPt_ge_a M K k.val) (binPt_le_one M K (k.val + 1) (by omega))
    -- Pick a seller `j_k` maximizing `s j (binPt M K k.val)`
    obtain ⟨jk, _, hjk_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j => s j (binPt M K k.val)) Finset.univ_nonempty
    have hptwise : ∀ v ∈ Icc (binPt M K k.val) (binPt M K (k.val + 1)),
        S v ≤ s jk v + 2 * h := by
      intro v hv
      have hwidth : |v - binPt M K k.val| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
        have hdiff : binPt M K (k.val + 1) - binPt M K k.val = h := by
          unfold binPt; push_cast; ring
        linarith [hv.2]
      have hS_le : S v ≤ s jk (binPt M K k.val) + h := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have hlip := abs_lSurplus_sub_le' M (mechs j) (vs_effDist_monotoneOn θ j)
          (fun x hx => ⟨effDist_nonneg θ j hx, effDist_le_one θ j hx⟩)
          (binPt_le_one M K k.val (by omega)) (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
        have h1 : s j v - s j (binPt M K k.val) ≤ h := (le_abs_self _).trans (hlip.trans hwidth)
        have h2 := hjk_max j (Finset.mem_univ j)
        linarith
      have hjk_lip := abs_lSurplus_sub_le' M (mechs jk) (vs_effDist_monotoneOn θ jk)
        (fun x hx => ⟨effDist_nonneg θ jk hx, effDist_le_one θ jk hx⟩)
        (binPt_le_one M K k.val (by omega)) (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
      have h3 : s jk (binPt M K k.val) - s jk v ≤ h := by
        have := neg_le_abs (s jk v - s jk (binPt M K k.val))
        linarith
      linarith
    -- Rewrite the integral on bin `k` as `∫ S * f - ∑ j, p k j * ∫ s_j * f`
    have hS_k_int := hS_int.mono_set hsub_a1
    have hθs_k_int : ∀ j, IntervalIntegrable (fun v => θ.θ j v * s j v * M.f v) volume
        (binPt M K k.val) (binPt M K (k.val + 1)) := fun j => (hθs_int j).mono_set hsub_a1
    have hrew_bin : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v =
        (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v) -
        ∑ j : Fin M.m, p k (em.symm j) *
          ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v := by
      have hfun : (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v) =
          (fun v => S v * M.f v - ∑ j : Fin M.m, θ.θ j v * s j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hS_k_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_k_int j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_k_int j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ binPt M K (k.val + 1) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hle_bin] at hmem
      have ht_oo : t ∈ Ioo (binPt M K k.val) (binPt M K (k.val + 1)) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      have hθt : θ.θ j t = p k (em.symm j) := by
        rw [hθ_eq]
        exact piecewiseStrat_eq_on_bin M K _ _ _ k j ht_oo
      rw [hθt]; ring
    rw [hrew_bin]
    have hS_upper : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v ≤
        (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v) +
        2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
      have hsjk_int : IntervalIntegrable (fun v => s jk v * M.f v) volume
          (binPt M K k.val) (binPt M K (k.val + 1)) :=
        ((hs_cont jk).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le |>.mono_set hsub_a1
      have h2hf_int : IntervalIntegrable (fun v => 2 * h * M.f v) volume
          (binPt M K k.val) (binPt M K (k.val + 1)) :=
        (M.f_intervalIntegrable (binPt_le_one M K k.val (by omega))
          (binPt_le_one M K (k.val + 1) (by omega))).const_mul _
      calc ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v
          ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), (s jk v * M.f v + 2 * h * M.f v) := by
            apply intervalIntegral.integral_mono_on hle_bin hS_k_int (hsjk_int.add h2hf_int)
            intro v hv
            have hfnn := M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
            have := mul_le_mul_of_nonneg_right (hptwise v hv) hfnn
            linarith
        _ = (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v) +
            2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
            rw [intervalIntegral.integral_add hsjk_int h2hf_int, intervalIntegral.integral_const_mul,
                M.integral_f (binPt_le_one M K k.val (by omega)) (binPt_le_one M K (k.val + 1) (by omega))]
    -- Nash condition in bin `k`: `∫ s jk * f ≤ ∑ j, p k (em.symm j) * ∫ s j * f`
    have hnash_k : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v ≤
        ∑ j : Fin M.m, p k (em.symm j) *
          ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v := by
      have h1 := hp_nash k (em.symm jk)
      dsimp only [u] at h1
      rw [Equiv.apply_symm_apply] at h1
      have hsum_eq : ∑ l : Fin (d + 1), p k l *
          (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s (em l) v * M.f v) =
          ∑ j : Fin M.m, p k (em.symm j) *
          (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v) := by
        rw [← Equiv.sum_comp em]
        refine Finset.sum_congr rfl fun l _ => by simp
      linarith
    linarith
  -- Sum over all `k : Fin (K + 1)`
  calc ∑ k : Fin (K + 1),
        ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
          (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v
      ≤ ∑ k : Fin (K + 1), 2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) :=
        Finset.sum_le_sum fun k _ => hbin_bound k
    _ = 2 * h * ∑ k : Fin (K + 1), (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
        rw [← Finset.mul_sum]
    _ = 2 * h * (M.F 1 - M.F M.a) := by
        congr 1
        have hteles : ∀ r : ℕ,
            ∑ k ∈ Finset.range r, (M.F (binPt M K (k + 1)) - M.F (binPt M K k)) =
              M.F (binPt M K r) - M.F (binPt M K 0) := by
          intro r; induction r with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, ih]; ring
        rw [Fin.sum_univ_eq_sum_range (fun k => M.F (binPt M K (k + 1)) - M.F (binPt M K k)) (K + 1),
            hteles (K + 1), binPt_top, binPt_zero]
    _ = 2 * (1 - M.a) / ((K : ℝ) + 1) := by
        rw [M.hF_1, M.hF_a]; dsimp only [h]; ring

/-- **Proposition 1 (existence)**: for any market `M` and any profile of lotteries over
hierarchical mechanisms `mechs : Fin M.m → Lottery`, there exists a sequentially
rational visit strategy `θ : VisitStrategy M`. -/
theorem prop1_sr_exists_lottery (M : Market) (mechs : Fin M.m → Lottery) :
    ∃ θ : VisitStrategy M, IsSRL M mechs θ := by
  choose θSeq hθSeq using fun K => exists_approx_sr_visit_lottery M mechs K
  obtain ⟨θstar, φ, hφ_mono, hF_unif⟩ := exists_unif_limit_visitStrategy M θSeq
  refine ⟨θstar, ?_⟩
  let sStar : Fin M.m → ℝ → ℝ := fun j v => lSurplus M (mechs j) (effDist M θstar j) v
  let SStar : ℝ → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty (fun j => sStar j v)
  let sSeq : ℕ → Fin M.m → ℝ → ℝ := fun r j v => lSurplus M (mechs j) (effDist M (θSeq (φ r)) j) v
  let SSeq : ℕ → ℝ → ℝ := fun r v => Finset.univ.sup' Finset.univ_nonempty (fun j => sSeq r j v)
  have hG_Icc : ∀ j, ∀ v ≤ 1, effDist M θstar j v ∈ Icc (0 : ℝ) 1 := fun j v hv =>
    ⟨effDist_nonneg θstar j hv, effDist_le_one θstar j hv⟩
  have hF_tendsto : ∀ j : Fin M.m, ∀ v ≤ 1,
      Tendsto (fun r => effDist M (θSeq (φ r)) j v) atTop (𝓝 (effDist M θstar j v)) := by
    intro j v hv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / 2) (half_pos hε)
    exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j v hv) (half_lt_self hε)⟩
  have halloc_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ≤ 1,
      |lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
        lAlloc M (mechs j) (effDist M θstar j) v| ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / ((M.n : ℝ) - 1)) (div_pos hε M.n_sub_one_pos_real)
    refine ⟨R, fun r hr j v hv => ?_⟩
    calc |lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
            lAlloc M (mechs j) (effDist M θstar j) v|
        ≤ ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) :=
          abs_lAlloc_sub_lAlloc_le M (mechs j) (div_pos hε M.n_sub_one_pos_real).le
            (vs_effDist_monotoneOn _ _) (vs_effDist_monotoneOn _ _)
            (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
            (hG_Icc j) (fun x hx => hR r hr j x hx) hv
      _ = ε := mul_div_cancel₀ ε M.n_sub_one_pos_real.ne'
  have hsurplus_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      |sSeq r j v - sStar j v| ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / ((M.n : ℝ) - 1)) (div_pos hε M.n_sub_one_pos_real)
    refine ⟨R, fun r hr j v hv => ?_⟩
    calc |sSeq r j v - sStar j v|
        ≤ ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) :=
          abs_lSurplus_sub_lSurplus_le M (mechs j) (div_pos hε M.n_sub_one_pos_real).le
            (vs_effDist_monotoneOn _ _) (vs_effDist_monotoneOn _ _)
            (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
            (hG_Icc j) (fun x hx => hR r hr j x hx) hv.1 hv.2
      _ = ε := mul_div_cancel₀ ε M.n_sub_one_pos_real.ne'
  have hsup_diff : ∀ {a b : Fin M.m → ℝ} {ε : ℝ}, (∀ j, |a j - b j| ≤ ε) →
      |Finset.univ.sup' Finset.univ_nonempty a - Finset.univ.sup' Finset.univ_nonempty b| ≤ ε := by
    intro a b ε hab
    rw [abs_le]
    constructor
    · have hle : Finset.univ.sup' Finset.univ_nonempty b ≤ Finset.univ.sup' Finset.univ_nonempty a + ε := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have h1 : b j - a j ≤ ε := by
          have := hab j; rw [abs_sub_comm] at this; exact (le_abs_self _).trans this
        have h2 : a j ≤ Finset.univ.sup' Finset.univ_nonempty a := Finset.le_sup' a (Finset.mem_univ j)
        linarith
      linarith
    · have hle : Finset.univ.sup' Finset.univ_nonempty a ≤ Finset.univ.sup' Finset.univ_nonempty b + ε := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have h1 : a j - b j ≤ ε := (le_abs_self _).trans (hab j)
        have h2 : b j ≤ Finset.univ.sup' Finset.univ_nonempty b := Finset.le_sup' b (Finset.mem_univ j)
        linarith
      linarith
  have hcont_S : ∀ θ : VisitStrategy M,
      ContinuousOn (fun v => Finset.univ.sup' Finset.univ_nonempty
        (fun j => lSurplus M (mechs j) (effDist M θ j) v)) (Icc M.a 1) := fun θ =>
    continuousOn_sup'_finset Finset.univ Finset.univ_nonempty
      (fun j v => lSurplus M (mechs j) (effDist M θ j) v)
      (fun j _ => (lSurplus_continuousOn M (mechs j) (effDist M θ j) (vs_effDist_monotoneOn θ j)
        (fun x hx => effDist_nonneg θ j hx) (fun x hx => effDist_le_one θ j hx)).mono Icc_subset_Iic_self)
  have hS_lim : Tendsto (fun r => ∫ v in M.a..1, SSeq r v * M.f v) atTop
      (𝓝 (∫ v in M.a..1, SStar v * M.f v)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
    refine ⟨R, fun r hr => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun v => SSeq r v * M.f v) volume M.a 1 :=
      ((hcont_S (θSeq (φ r))).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    have hi2 : IntervalIntegrable (fun v => SStar v * M.f v) volume M.a 1 :=
      ((hcont_S θstar).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc |∫ v in M.a..1, (SSeq r v * M.f v - SStar v * M.f v)|
        ≤ ∫ v in M.a..1, |SSeq r v * M.f v - SStar v * M.f v| :=
          intervalIntegral.abs_integral_le_integral_abs M.ha1.le
      _ ≤ ∫ v in M.a..1, (ε / 2) * M.f v := by
          apply intervalIntegral.integral_mono_on M.ha1.le (hi1.sub hi2).abs
            ((M.f_intervalIntegrable M.ha1.le le_rfl).const_mul _)
          intro v hv
          have hfnn := M.f_nonneg_Iic hv.2
          rw [← sub_mul, abs_mul, abs_of_nonneg hfnn]
          exact mul_le_mul_of_nonneg_right
            (hsup_diff fun j => hR r hr j v ⟨M.ha0.trans hv.1, hv.2⟩) hfnn
      _ = ε / 2 := by
          rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le le_rfl, M.hF_1, M.hF_a]
          ring
      _ < ε := half_lt_self hε
  have hvisit_lim : ∀ j : Fin M.m,
      Tendsto (fun r => ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v) atTop
        (𝓝 (∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v)) := by
    intro j
    have hrew_r : ∀ r, ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v =
        sSeq r j 1 - sSeq r j M.a * effDist M (θSeq (φ r)) j M.a -
        ∫ v in M.a..1, lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v := by
      intro r
      have hcomm : (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) =
          (fun v => sSeq r j v * ((θSeq (φ r)).θ j v * M.f v)) := by ext v; ring
      rw [hcomm]
      exact integral_lSurplus_mul_visit_eq M (mechs j) (θSeq (φ r)) j
    have hrew_star : ∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v =
        sStar j 1 - sStar j M.a * effDist M θstar j M.a -
        ∫ v in M.a..1, lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v := by
      have hcomm : (fun v => θstar.θ j v * sStar j v * M.f v) =
          (fun v => sStar j v * (θstar.θ j v * M.f v)) := by ext v; ring
      rw [hcomm]
      exact integral_lSurplus_mul_visit_eq M (mechs j) θstar j
    simp_rw [hrew_r]; rw [hrew_star]
    have hs1_lim : Tendsto (fun r => sSeq r j 1) atTop (𝓝 (sStar j 1)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
      exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j 1 ⟨zero_le_one, le_rfl⟩) (half_lt_self hε)⟩
    have hsa_lim : Tendsto (fun r => sSeq r j M.a) atTop (𝓝 (sStar j M.a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
      exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j M.a ⟨M.ha0, M.ha1.le⟩) (half_lt_self hε)⟩
    have hFa_lim : Tendsto (fun r => effDist M (θSeq (φ r)) j M.a) atTop (𝓝 (effDist M θstar j M.a)) :=
      hF_tendsto j M.a M.ha1.le
    have hprod_lim : Tendsto (fun r => ∫ v in M.a..1,
        lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v) atTop
        (𝓝 (∫ v in M.a..1, lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₁, hR₁⟩ := halloc_unif (ε / 4) (by linarith)
      obtain ⟨R₂, hR₂⟩ := hF_unif (ε / 4) (by linarith)
      refine ⟨max R₁ R₂, fun r hr => ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntervalIntegrable
          (fun v => lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v)
          volume M.a 1 :=
        (lAlloc_intervalIntegrable M (mechs j) (effDist M (θSeq (φ r)) j)
          (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx) M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]; exact (effDist_continuousOn _ _).mono Icc_subset_Iic_self)
      have hi2 : IntervalIntegrable
          (fun v => lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)
          volume M.a 1 :=
        (lAlloc_intervalIntegrable M (mechs j) (effDist M θstar j)
          (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx) M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]; exact (effDist_continuousOn _ _).mono Icc_subset_Iic_self)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc |∫ v in M.a..1, (lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
              lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)|
          ≤ ∫ v in M.a..1, |lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
              lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v| :=
            intervalIntegral.abs_integral_le_integral_abs M.ha1.le
        _ ≤ ∫ _ in M.a..1, (ε / 2) := by
            apply intervalIntegral.integral_mono_on M.ha1.le (hi1.sub hi2).abs intervalIntegrable_const
            intro v hv
            have hsplit : lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
                lAlloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v =
                (lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                  lAlloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v +
                lAlloc M (mechs j) (effDist M θstar j) v *
                  (effDist M (θSeq (φ r)) j v - effDist M θstar j v) := by ring
            rw [hsplit]
            have hF1_le : |effDist M (θSeq (φ r)) j v| ≤ 1 := by
              rw [abs_of_nonneg (effDist_nonneg _ _ hv.2)]; exact effDist_le_one _ _ hv.2
            have ha2_le : |lAlloc M (mechs j) (effDist M θstar j) v| ≤ 1 := by
              rw [abs_of_nonneg (lAlloc_nonneg M (mechs j) _ (fun x hx => effDist_nonneg _ _ hx) hv.2)]
              exact lAlloc_le_one M (mechs j) _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
                (fun x hx => effDist_le_one _ _ hx) hv.2
            have h1 := hR₁ r (le_of_max_le_left hr) j v hv.2
            have h2 := hR₂ r (le_of_max_le_right hr) j v hv.2
            calc |(lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    lAlloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v +
                  lAlloc M (mechs j) (effDist M θstar j) v *
                    (effDist M (θSeq (φ r)) j v - effDist M θstar j v)|
                ≤ |(lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    lAlloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v| +
                  |lAlloc M (mechs j) (effDist M θstar j) v *
                    (effDist M (θSeq (φ r)) j v - effDist M θstar j v)| := abs_add_le _ _
              _ = |lAlloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    lAlloc M (mechs j) (effDist M θstar j) v| * |effDist M (θSeq (φ r)) j v| +
                  |lAlloc M (mechs j) (effDist M θstar j) v| *
                    |effDist M (θSeq (φ r)) j v - effDist M θstar j v| := by rw [abs_mul, abs_mul]
              _ ≤ (ε / 4) * 1 + 1 * (ε / 4) :=
                  add_le_add (mul_le_mul h1 hF1_le (abs_nonneg _) (by linarith))
                    (mul_le_mul ha2_le h2 (abs_nonneg _) zero_le_one)
              _ = ε / 2 := by ring
        _ = (1 - M.a) * (ε / 2) := by simp; ring
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (by linarith [M.ha0]) (by linarith)
        _ < ε := by linarith
    exact (hs1_lim.sub (hsa_lim.mul hFa_lim)).sub hprod_lim
  have hθs_star_int : ∀ j, IntervalIntegrable (fun v => θstar.θ j v * sStar j v * M.f v) volume M.a 1 := by
    intro j
    have hcomm : (fun v => θstar.θ j v * sStar j v * M.f v) =
        (fun v => (θstar.θ j v * M.f v) * sStar j v) := by ext v; ring
    rw [hcomm]
    exact (θstar.mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
      (by rw [uIcc_of_le M.ha1.le]
          exact (lSurplus_continuousOn M (mechs j) (effDist M θstar j) (vs_effDist_monotoneOn _ _)
            (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)).mono Icc_subset_Iic_self)
  have hSStar_int : IntervalIntegrable (fun v => SStar v * M.f v) volume M.a 1 :=
    ((hcont_S θstar).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
  have hgap_star_int : IntervalIntegrable
      (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) volume M.a 1 := by
    have hrew : (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) =
        (fun v => SStar v * M.f v - ∑ j : Fin M.m, θstar.θ j v * sStar j v * M.f v) := by
      ext v; rw [sub_mul, Finset.sum_mul]
    rw [hrew]
    exact hSStar_int.sub (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_star_int j)
  have hgap_lim : Tendsto (fun r => ∫ v in M.a..1,
      (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v) atTop
      (𝓝 (∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v)) := by
    have hrew_seq : ∀ r, ∫ v in M.a..1, (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v =
        (∫ v in M.a..1, SSeq r v * M.f v) -
        ∑ j : Fin M.m, ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v := by
      intro r
      have hθs_r : ∀ j, IntervalIntegrable (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) volume M.a 1 := by
        intro j
        have hcomm : (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) =
            (fun v => ((θSeq (φ r)).θ j v * M.f v) * sSeq r j v) := by ext v; ring
        rw [hcomm]
        exact ((θSeq (φ r)).mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]
              exact (lSurplus_continuousOn M (mechs j) (effDist M (θSeq (φ r)) j) (vs_effDist_monotoneOn _ _)
                (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)).mono Icc_subset_Iic_self)
      have hSr_int : IntervalIntegrable (fun v => SSeq r v * M.f v) volume M.a 1 :=
        ((hcont_S (θSeq (φ r))).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
      have hfun : (fun v => (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v) =
          (fun v => SSeq r v * M.f v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hSr_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_r j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_r j)]
    have hrew_st : ∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v =
        (∫ v in M.a..1, SStar v * M.f v) -
        ∑ j : Fin M.m, ∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v := by
      have hfun : (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) =
          (fun v => SStar v * M.f v - ∑ j : Fin M.m, θstar.θ j v * sStar j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hSStar_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_star_int j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_star_int j)]
    simp_rw [hrew_seq]; rw [hrew_st]
    exact hS_lim.sub (tendsto_sum_finset Finset.univ _ _ fun j _ => hvisit_lim j)
  have hupper_lim : Tendsto (fun r : ℕ => 2 * (1 - M.a) / (((φ r : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun r : ℕ => (((φ r : ℕ) : ℝ) + 1)) atTop atTop := by
      have : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa [Nat.cast_add] using this
    exact tendsto_const_nhds.div_atTop hnat
  have hgap_nonpos : ∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v ≤ 0 :=
    le_of_tendsto_of_tendsto' hgap_lim hupper_lim (fun r => hθSeq (φ r))
  have hgap_nn_on : ∀ v ∈ Icc M.a 1,
      0 ≤ (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v := by
    intro v hv
    apply mul_nonneg _ (M.hf_pos v hv).le
    have hle : ∑ j : Fin M.m, θstar.θ j v * sStar j v ≤ ∑ j : Fin M.m, θstar.θ j v * SStar v :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l => sStar l v) (Finset.mem_univ j))
          (θstar.hnonneg j v)
    rw [← Finset.sum_mul, θstar.hsum v hv, one_mul] at hle
    linarith
  have hgap_eq_zero : ∫ v in Ioc M.a 1,
      (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v = 0 := by
    rw [← intervalIntegral.integral_of_le M.ha1.le]
    exact le_antisymm hgap_nonpos (intervalIntegral.integral_nonneg M.ha1.le hgap_nn_on)
  have hgap_ae_zero : ∀ᵐ v ∂(volume.restrict (Ioc M.a 1)),
      (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v = 0 := by
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc M.a 1)]
        (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) := by
      change ∀ᵐ v ∂(volume.restrict (Ioc M.a 1)),
        0 ≤ (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun v hv => hgap_nn_on v (Ioc_subset_Icc_self hv)
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hgap_star_int.1).mp hgap_eq_zero
  unfold IsSRL
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hgap_ae_zero
  have hne_a : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
  filter_upwards [hgap_ae_zero, hne_a] with v hv hva hv_Icc j k hθj_pos
  have hv_Ioc : v ∈ Ioc M.a 1 := ⟨lt_of_le_of_ne hv_Icc.1 (Ne.symm hva), hv_Icc.2⟩
  have hzero := hv hv_Ioc
  have hfpos : 0 < M.f v := M.hf_pos v hv_Icc
  have hdiff0 : SStar v - ∑ l : Fin M.m, θstar.θ l v * sStar l v = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hfpos.ne'
  have hsum_zero : ∑ l : Fin M.m, θstar.θ l v * (SStar v - sStar l v) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, θstar.hsum v hv_Icc, one_mul]
    exact hdiff0
  have hterm_nn : ∀ l ∈ Finset.univ, 0 ≤ θstar.θ l v * (SStar v - sStar l v) := fun l _ =>
    mul_nonneg (θstar.hnonneg l v)
      (sub_nonneg.mpr (Finset.le_sup' (fun r => sStar r v) (Finset.mem_univ l)))
  have hj_term_zero : θstar.θ j v * (SStar v - sStar j v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero j (Finset.mem_univ j)
  have hSj : SStar v = sStar j v := by
    have := (mul_eq_zero.mp hj_term_zero).resolve_left hθj_pos.ne'
    linarith
  have hk_le : sStar k v ≤ SStar v := Finset.le_sup' (fun r => sStar r v) (Finset.mem_univ k)
  linarith

end CompetingLotteries
