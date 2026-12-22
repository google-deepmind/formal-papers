module

public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

/-!
# Iterated-Integral Representation of Single-Variable Multiple Polylogarithms

Iterated-integral representation of the single-variable complex multiple polylogarithm
`MultipleZeta.multiplePolylog` on the open unit disk $\{|z| < 1\}$ in terms of straight-line
iterated path integrals (`MultipleZeta.iteratedIntegral`) along `MultipleZeta.singleMplForms`,
together with repeated-unit specializations.

## Main declarations

- `MultipleZeta.multiplePolylog_eq_iteratedIntegral`: for $\forall c \in k,\, 1 \le c$ and
  $\|x\| < 1$, `multiplePolylog k x = iteratedIntegral 0 x (singleMplForms k)`
- `MultipleZeta.singleMplForms_replicate_one`: `singleMplForms (List.replicate r 1)` equals
  `List.replicate r (oneSubForm 1)`
- `MultipleZeta.iteratedIntegral_replicate_oneSubForm_one`: iterated integral of $r$ copies of
  `oneSubForm 1` from $0$ to $z$ ($\|z\| < 1$) equals $(- \log(1 - z))^r / r!$
- `MultipleZeta.multiplePolylog_replicate_one_ofReal`: real-argument specialization
  $\mathrm{Li}_{\{1\}^r}(x) = \frac{(-1)^r}{r!}\,(\log(1 - x))^r$ for $|x| < 1$
- `MultipleZeta.iteratedIntegral_zero_oneHalf_pair_oneSubForm`: concrete depth-$2$ evaluation
  $\int_0^{1/2} \frac{dt}{1 - t}\,\frac{dt}{1 - t} = \frac{(\log(1/2))^2}{2}$

## References

* Ce Xu, Jianqiang Zhao, *Explicit Relations of Some Variants of Convoluted Multiple Zeta
  Values*, arXiv:2103.01377 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset MeasureTheory Set
open scoped Topology

section IteratedIntegralPolylog

private lemma pathIntStep_congr_segment {a b : ℂ} {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f₁ (a + (u : ℂ) * (b - a)) = f₂ (a + (u : ℂ) * (b - a)))
    (hg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g₁ (a + (u : ℂ) * (b - a)) = g₂ (a + (u : ℂ) * (b - a))) :
    pathIntStep a f₁ g₁ b = pathIntStep a f₂ g₂ b := by
  rw [pathIntStep_def, pathIntStep_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hf u hu, hg u hu]

private lemma foldl_pathIntStep_congr {a b : ℂ} {fs₁ fs₂ : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hlen : fs₁.length = fs₂.length)
    (hfs : ∀ (i : ℕ) (hi₁ : i < fs₁.length) (hi₂ : i < fs₂.length),
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, fs₁[i] (a + (u : ℂ) * (b - a)) = fs₂[i] (a + (u : ℂ) * (b - a)))
    (hg : ∀ v ∈ Set.Icc (0 : ℝ) 1, g₁ (a + (v : ℂ) * (b - a)) = g₂ (a + (v : ℂ) * (b - a))) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (fs₁.foldl (fun h f ↦ pathIntStep a f h) g₁) (a + (v : ℂ) * (b - a)) =
        (fs₂.foldl (fun h f ↦ pathIntStep a f h) g₂) (a + (v : ℂ) * (b - a)) := by
  induction fs₁ generalizing fs₂ g₁ g₂ with
  | nil =>
    cases fs₂ with
    | nil => exact hg
    | cons _ _ => simp at hlen
  | cons f₁ rest₁ ih =>
    cases fs₂ with
    | nil => simp at hlen
    | cons f₂ rest₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldl_cons]
      refine ih hlen (fun i hi₁ hi₂ u hu ↦
        hfs (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) u hu) (fun w hw ↦ ?_)
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hw_pos : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw0)
        refine pathIntStep_congr_segment (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [show a + (u : ℂ) * (a + (w : ℂ) * (b - a) - a) =
            a + (((u * w : ℝ) : ℂ)) * (b - a) by push_cast; ring]
          exact hfs 0 (Nat.succ_pos _) (Nat.succ_pos _) (u * w)
            ⟨mul_pos hu.1 hw_pos, (mul_le_of_le_one_right hu.1.le hw.2).trans_lt hu.2⟩
        · rw [show a + (u : ℂ) * (a + (w : ℂ) * (b - a) - a) =
            a + (((u * w : ℝ) : ℂ)) * (b - a) by push_cast; ring]
          exact hg (u * w)
            ⟨mul_nonneg hu.1.le hw.1, (mul_le_of_le_one_right hu.1.le hw.2).trans hu.2.le⟩

private lemma norm_natCast_add_one (N : ℕ) : ‖(N + 1 : ℂ)‖ = (N + 1 : ℝ) := by
  rw [show (N + 1 : ℂ) = ((N + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma norm_ofReal_mul_lt_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) : ‖(u : ℂ) * w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  exact (mul_le_of_le_one_left (norm_nonneg w) hu1).trans_lt hw

private noncomputable def mplFinSum (s : List ℕ) (N : ℕ) : ℂ :=
  ∑ k : {k : Fin s.length → Fin N // StrictAnti k},
    ∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℂ) ^ s[i])

private lemma mplFinSum_nil (N : ℕ) : mplFinSum [] N = 1 := by
  let _ : Unique {k : Fin 0 → Fin N // StrictAnti k} :=
    ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩⟩, fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  rw [mplFinSum, Fintype.sum_unique]; simp

private lemma mplFinSum_cons_eq_sum_range (b : ℕ) (tl : List ℕ) (N : ℕ) :
    mplFinSum (b :: tl) N = ∑ m ∈ range N, mplFinSum tl m / ((m + 1 : ℂ) ^ b) := by
  induction N with
  | zero =>
    rw [mplFinSum, range_zero, sum_empty]
    let _ : IsEmpty {k : Fin (b :: tl).length → Fin 0 // StrictAnti k} := ⟨fun k ↦ (k.val 0).elim0⟩
    exact Fintype.sum_empty _
  | succ N ih =>
    rw [sum_range_succ, ← ih, mplFinSum, mplFinSum, mplFinSum]
    dsimp only [List.length_cons]
    let e : ({k : Fin (tl.length + 1) → Fin N // StrictAnti k} ⊕
        {k : Fin tl.length → Fin N // StrictAnti k}) ≃
        {k : Fin (tl.length + 1) → Fin (N + 1) // StrictAnti k} :=
      { toFun
          | Sum.inl k => ⟨fun i ↦ Fin.castSucc (k.val i),
              fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (k.property hij)⟩
          | Sum.inr k => ⟨Fin.cons (Fin.last N) (fun i ↦ Fin.castSucc (k.val i)),
              fun i₁ i₂ ↦ by
                refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
                  refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
                · exact (lt_irrefl _ hij).elim
                · simp
                · exact (not_lt_of_gt (Fin.succ_pos i₁') hij).elim
                · simpa using Fin.castSucc_lt_castSucc_iff.mpr (k.property
                    (Fin.succ_lt_succ_iff.mp hij))⟩
        invFun := fun k ↦ if h : (k.val 0 : ℕ) < N then
            Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), lt_of_le_of_lt (k.property.antitone
                (Fin.zero_le i)) h⟩,
              fun _ _ hij ↦ k.property hij⟩
          else Sum.inr ⟨fun i ↦ ⟨(k.val i.succ : ℕ),
              lt_of_lt_of_le (k.property (Fin.succ_pos i)) (Nat.lt_succ_iff.mp (k.val 0).isLt)⟩,
            fun _ _ hij ↦ k.property (Fin.succ_lt_succ_iff.mpr hij)⟩
        left_inv
          | Sum.inl k => by simp [(k.val 0).isLt]
          | Sum.inr k => by simp
        right_inv := fun k ↦ by
          by_cases h : (k.val 0 : ℕ) < N
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have hk0 := (k.val 0).isLt
            have h0 : k.val 0 = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
            exact Subtype.ext (funext fun i ↦ Fin.cases h0.symm (fun _ ↦ rfl) i) }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.prod_univ_succ]; simp [e, div_eq_mul_inv, mul_comm]

private lemma norm_prod_inv_pow_le_one {N : ℕ} (s : List ℕ) (k : Fin s.length → Fin N) :
    ‖∏ i : Fin s.length, 1 / (((k i : ℕ) + 1 : ℂ) ^ s[i])‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_div, norm_one, norm_pow, norm_natCast_add_one]
  exact div_le_one_of_le₀
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k i : ℕ)])) (by positivity)

private lemma norm_mplFinSum_le (s : List ℕ) (N : ℕ) :
    ‖mplFinSum s N‖ ≤ (N : ℝ) ^ s.length := by
  rw [mplFinSum]
  have hcard : Fintype.card {k : Fin s.length → Fin N // StrictAnti k} ≤ N ^ s.length :=
    (Fintype.card_subtype_le _).trans (by simp)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : {k : Fin s.length → Fin N // StrictAnti k},
        ‖∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℂ) ^ s[i])‖
      ≤ ∑ _ : {k : Fin s.length → Fin N // StrictAnti k}, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ norm_prod_inv_pow_le_one s k.val
    _ = (Fintype.card {k : Fin s.length → Fin N // StrictAnti k} : ℝ) := by simp
    _ ≤ (N : ℝ) ^ s.length := by exact_mod_cast hcard

private lemma norm_mplFinSum_div_pow_le (s : List ℕ) (b N : ℕ) :
    ‖mplFinSum s N / ((N + 1 : ℂ) ^ b)‖ ≤ (N : ℝ) ^ s.length := by
  rw [norm_div, norm_pow, norm_natCast_add_one]
  exact (div_le_self (norm_nonneg _)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]))).trans (norm_mplFinSum_le s N)

private lemma summable_norm_mplFinSum_pow {s : List ℕ} {a : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun N : ℕ ↦ ‖mplFinSum s N * z ^ (N + 1) / ((N + 1 : ℂ) ^ a)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one s.length (r := ‖z‖)
      (by rwa [Real.norm_of_nonneg (norm_nonneg z)])).mul_left ‖z‖)
  rw [mul_div_right_comm, norm_mul, norm_pow, pow_succ']
  calc ‖mplFinSum s N / ((N + 1 : ℂ) ^ a)‖ * (‖z‖ * ‖z‖ ^ N)
      ≤ (N : ℝ) ^ s.length * (‖z‖ * ‖z‖ ^ N) :=
        mul_le_mul_of_nonneg_right (norm_mplFinSum_div_pow_le s a N) (by positivity)
    _ = ‖z‖ * ((N : ℝ) ^ s.length * ‖z‖ ^ N) := by ring

private def strictAntiConsEquiv (a : ℕ) (rest : List ℕ) :
    {m : Fin (a :: rest).length → ℕ // StrictAnti m} ≃
      Σ N : ℕ, {k : Fin rest.length → Fin N // StrictAnti k} where
  toFun m := ⟨m.val 0, ⟨fun i ↦ ⟨m.val i.succ, m.property (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.property (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.val i).val), fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
      refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
    · exact (lt_irrefl _ hi).elim
    · simp
    · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
    · simp only [Fin.cons_succ]; exact p.2.property (Fin.succ_lt_succ_iff.mp hi)⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

private lemma multiplePolylog_cons_eq_tsum_mplFinSum (a : ℕ) (rest : List ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    multiplePolylog (a :: rest) z =
      ∑' N : ℕ, mplFinSum rest N * z ^ (N + 1) / ((N + 1 : ℂ) ^ a) := by
  let g : (Σ N : ℕ, {k : Fin rest.length → Fin N // StrictAnti k}) → ℂ := fun p ↦
    (z ^ (p.1 + 1) / ((p.1 + 1 : ℂ) ^ a)) *
      ∏ i : Fin rest.length, 1 / (((p.2.val i : ℕ) + 1 : ℂ) ^ rest[i])
  have hlen : (a :: rest).length = rest.length + 1 := rfl
  have hrew : multiplePolylog (a :: rest) z = ∑' p, g p := by
    rw [multiplePolylog_cons, ← (strictAntiConsEquiv a rest).symm.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    dsimp only [g]
    change z ^ (p.1 + 1) * _ = _
    rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_succ, ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ ↦ ?_)
    · simp [strictAntiConsEquiv, div_eq_mul_inv]
    · simp [strictAntiConsEquiv]
  have hsum_p : Summable fun p ↦ ‖g p‖ := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((summable_pow_mul_geometric_of_norm_lt_one rest.length (r := ‖z‖)
        (by rwa [Real.norm_of_nonneg (norm_nonneg z)])).mul_left ‖z‖)
    rw [tsum_fintype]
    have hcard : Fintype.card {k : Fin rest.length → Fin N // StrictAnti k} ≤ N ^ rest.length :=
      (Fintype.card_subtype_le _).trans (by simp)
    calc ∑ m : {k : Fin rest.length → Fin N // StrictAnti k}, ‖g ⟨N, m⟩‖
        ≤ ∑ _ : {k : Fin rest.length → Fin N // StrictAnti k}, ‖z‖ ^ (N + 1) := by
          refine sum_le_sum fun m _ ↦ ?_
          dsimp only [g]
          rw [norm_mul, norm_div, norm_pow, norm_pow, norm_natCast_add_one]
          exact (mul_le_of_le_one_right (by positivity)
            (norm_prod_inv_pow_le_one rest m.val)).trans
            (div_le_self (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      _ = (Fintype.card {k : Fin rest.length → Fin N // StrictAnti k} : ℝ) * ‖z‖ ^ (N + 1) := by
          simp
      _ ≤ ‖z‖ * ((N : ℝ) ^ rest.length * ‖z‖ ^ N) := by
          have hc : (Fintype.card {k : Fin rest.length → Fin N // StrictAnti k} : ℝ) ≤
              (N : ℝ) ^ rest.length := by exact_mod_cast hcard
          rw [pow_succ']
          calc (Fintype.card {k : Fin rest.length → Fin N // StrictAnti k} : ℝ) *
                (‖z‖ * ‖z‖ ^ N)
              ≤ (N : ℝ) ^ rest.length * (‖z‖ * ‖z‖ ^ N) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = ‖z‖ * ((N : ℝ) ^ rest.length * ‖z‖ ^ N) := by ring
  rw [hrew, hsum_p.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun N ↦ ?_
  rw [tsum_fintype, mplFinSum]; dsimp only [g]; rw [← mul_sum]; ring

private lemma foldl_invForm_tsum (r d : ℕ) (c : ℕ → ℂ)
    (hc : ∀ N : ℕ, ‖c N‖ ≤ (N : ℝ) ^ d) {z : ℂ} (hz : ‖z‖ < 1) :
    ((List.replicate r invForm).foldl (fun h f ↦ pathIntStep 0 f h)
      (fun w ↦ ∑' N : ℕ, c N * w ^ (N + 1))) z =
      ∑' N : ℕ, (c N / ((N + 1 : ℂ) ^ r)) * z ^ (N + 1) := by
  induction r generalizing c z with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ]
    simp only [List.foldl_cons]
    have hstep : ∀ w : ℂ, ‖w‖ < 1 →
        pathIntStep 0 invForm (fun t ↦ ∑' N : ℕ, c N * t ^ (N + 1)) w =
          ∑' N : ℕ, (c N / (N + 1 : ℂ)) * w ^ (N + 1) := fun w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; simp [zero_pow (Nat.succ_ne_zero _)]
      · let bound : ℕ → ℝ → ℝ := fun N _ ↦ ‖w‖ * ((N : ℝ) ^ d * ‖w‖ ^ N)
        have hsb : Summable fun N : ℕ ↦ ‖w‖ * ((N : ℝ) ^ d * ‖w‖ ^ N) :=
          (summable_pow_mul_geometric_of_norm_lt_one d (r := ‖w‖)
            (by rwa [Real.norm_of_nonneg (norm_nonneg w)])).mul_left ‖w‖
        have htsum := pathIntStep_tsum_left 0 invForm (fun N t ↦ c N * t ^ (N + 1)) w bound
          (fun N ↦ by
            have heq : EqOn
                (fun u : ℝ ↦ c N * (0 + (u : ℂ) * (w - 0)) ^ (N + 1) *
                  invForm (0 + (u : ℂ) * (w - 0)) * (w - 0))
                (fun u : ℝ ↦ c N * w ^ (N + 1) * (u : ℂ) ^ N) (uIoc 0 1) := fun u hu ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hu
              simp only [zero_add, sub_zero, invForm_apply, one_div]
              have huw : (u : ℂ) * w ≠ 0 :=
                mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hw0
              rw [pow_succ ((u : ℂ) * w) N, mul_assoc (c N), mul_inv_cancel_right₀ huw, mul_pow]
              ring
            exact ((by fun_prop : Continuous fun u : ℝ ↦
              c N * w ^ (N + 1) * (u : ℂ) ^ N).aestronglyMeasurable).congr
              (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ (heq hu).symm))
          (fun N u hu ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hu
            simp only [zero_add, sub_zero, invForm_apply, one_div, bound]
            have huw : (u : ℂ) * w ≠ 0 :=
              mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hw0
            rw [pow_succ ((u : ℂ) * w) N, mul_assoc (c N), mul_inv_cancel_right₀ huw,
              norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hu.1.le, mul_pow]
            have hu_nn : 0 ≤ u ^ N * ‖w‖ ^ N := mul_nonneg (pow_nonneg hu.1.le _) (by positivity)
            calc ‖c N‖ * (u ^ N * ‖w‖ ^ N) * ‖w‖
                ≤ (N : ℝ) ^ d * (1 * ‖w‖ ^ N) * ‖w‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (hc N)
                    (mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2) (by positivity))
                    hu_nn (by positivity)) (norm_nonneg w)
              _ = ‖w‖ * ((N : ℝ) ^ d * ‖w‖ ^ N) := by ring)
          (fun _ _ ↦ hsb)
          (by dsimp only [bound]; exact intervalIntegrable_const)
          (fun u hu ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hu
            let uw : ℂ := (u : ℂ) * w
            have huw_lt : ‖uw‖ < 1 := norm_ofReal_mul_lt_one hu.1.le hu.2 hw
            refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
              ((summable_pow_mul_geometric_of_norm_lt_one d (r := ‖uw‖)
                (by rwa [Real.norm_of_nonneg (norm_nonneg uw)])).mul_left ‖uw‖))
            simp only [zero_add, sub_zero]
            change ‖c N * uw ^ (N + 1)‖ ≤ ‖uw‖ * ((N : ℝ) ^ d * ‖uw‖ ^ N)
            rw [norm_mul, norm_pow, pow_succ']
            calc ‖c N‖ * (‖uw‖ * ‖uw‖ ^ N)
                ≤ (N : ℝ) ^ d * (‖uw‖ * ‖uw‖ ^ N) :=
                  mul_le_mul_of_nonneg_right (hc N) (by positivity)
              _ = ‖uw‖ * ((N : ℝ) ^ d * ‖uw‖ ^ N) := by ring)
        rw [htsum]
        refine tsum_congr fun N ↦ ?_
        rw [pathIntStep_const_mul_left, invForm_def, pathIntStep_zero_inv_mul_pow]; ring
    have hcongr := foldl_pathIntStep_congr (a := 0) (b := z)
      (fs₁ := List.replicate r invForm) (fs₂ := List.replicate r invForm)
      (g₁ := pathIntStep 0 invForm (fun t ↦ ∑' N : ℕ, c N * t ^ (N + 1)))
      (g₂ := fun w ↦ ∑' N : ℕ, (c N / (N + 1 : ℂ)) * w ^ (N + 1))
      rfl (fun _ _ _ _ _ ↦ rfl)
      (fun v hv ↦ by
        simp only [zero_add, sub_zero]
        exact hstep _ (norm_ofReal_mul_lt_one hv.1 hv.2 hz))
      1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul, zero_add, sub_zero] at hcongr
    rw [hcongr, ih (c := fun N ↦ c N / (N + 1 : ℂ)) (fun N ↦ by
      rw [norm_div, norm_natCast_add_one]
      exact (div_le_self (norm_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) N])).trans (hc N)) hz]
    refine tsum_congr fun N ↦ ?_
    rw [div_div, pow_succ' (N + 1 : ℂ) r]

/-- Iterated-integral representation of the single-variable multiple polylogarithm: for an
index list $k$ with $\forall c \in k,\, 1 \le c$ and $\|x\| < 1$, `multiplePolylog k x` equals
the straight-line iterated integral `iteratedIntegral 0 x (singleMplForms k)`. -/
theorem multiplePolylog_eq_iteratedIntegral {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    {x : ℂ} (hx : ‖x‖ < 1) :
    multiplePolylog k x = iteratedIntegral 0 x (singleMplForms k) := by
  induction k generalizing x with
  | nil => simp
  | cons a rest ih =>
    have ha : 1 ≤ a := hk a List.mem_cons_self
    have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem a hc)
    rw [singleMplForms_cons, iteratedIntegral_def, List.foldl_append, mplBlockForms_def,
      List.foldl_cons]
    have hseed : ∀ w : ℂ, ‖w‖ < 1 →
        pathIntStep 0 (oneSubForm 1) (fun z ↦ iteratedIntegral 0 z (singleMplForms rest)) w =
          ∑' N : ℕ, (mplFinSum rest N / (N + 1 : ℂ)) * w ^ (N + 1) := fun w hw ↦ by
      have hcongr_ih : pathIntStep 0 (oneSubForm 1)
          (fun z ↦ iteratedIntegral 0 z (singleMplForms rest)) w =
          pathIntStep 0 (oneSubForm 1) (multiplePolylog rest) w :=
        pathIntStep_congr_segment (fun _ _ ↦ rfl) fun u hu ↦ by
          simp only [zero_add, sub_zero]
          exact (ih hrest (norm_ofReal_mul_lt_one hu.1.le hu.2.le hw)).symm
      rw [hcongr_ih]
      cases rest with
      | nil =>
        have h := pathIntStep_zero_oneSubForm_pow (σ := 1) (z := w) (by simpa using hw) 0
        simp only [pow_zero, one_pow, zero_add] at h
        have hnil : multiplePolylog [] = fun _ : ℂ ↦ (1 : ℂ) := funext multiplePolylog_nil
        rw [hnil, oneSubForm_def, h]
        exact tsum_congr fun N ↦ by
          rw [mplFinSum_nil, Nat.cast_zero, zero_add, div_mul_eq_mul_div, one_mul]
      | cons b tl =>
        have hstep_congr : pathIntStep 0 (oneSubForm 1) (multiplePolylog (b :: tl)) w =
            pathIntStep 0 (oneSubForm 1)
              (fun z ↦ ∑' m : ℕ, (mplFinSum tl m / ((m + 1 : ℂ) ^ b)) * z ^ (m + 1)) w :=
          pathIntStep_congr_segment (fun _ _ ↦ rfl) fun u hu ↦ by
            simp only [zero_add, sub_zero]
            rw [multiplePolylog_cons_eq_tsum_mplFinSum b tl
              (norm_ofReal_mul_lt_one hu.1.le hu.2.le hw)]
            exact tsum_congr fun m ↦ by ring
        rw [hstep_congr]
        let C_form : ℝ := (1 - ‖w‖)⁻¹
        have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw
        let bound : ℕ → ℝ → ℝ := fun m _ ↦ C_form * ‖w‖ ^ 2 * ((m : ℝ) ^ tl.length * ‖w‖ ^ m)
        have hsb : Summable fun m : ℕ ↦ bound m 0 :=
          (summable_pow_mul_geometric_of_norm_lt_one tl.length (r := ‖w‖)
            (by rwa [Real.norm_of_nonneg (norm_nonneg w)])).mul_left (C_form * ‖w‖ ^ 2)
        have htsum := pathIntStep_tsum_left 0 (oneSubForm 1)
          (fun m z ↦ (mplFinSum tl m / ((m + 1 : ℂ) ^ b)) * z ^ (m + 1)) w bound
          (fun m ↦ by
            have hc : ContinuousOn
                (fun u : ℝ ↦ (mplFinSum tl m / ((m + 1 : ℂ) ^ b)) *
                  (0 + (u : ℂ) * (w - 0)) ^ (m + 1) *
                  oneSubForm 1 (0 + (u : ℂ) * (w - 0)) * (w - 0)) (Set.uIcc 0 1) := by
              rw [Set.uIcc_of_le zero_le_one]
              refine (((continuousOn_const.mul (by fun_prop)).mul ?_).mul continuousOn_const)
              intro u hu
              simp only [oneSubForm_apply, one_mul, zero_add, sub_zero]
              refine ContinuousAt.continuousWithinAt (continuousAt_const.div (by fun_prop) ?_)
              intro hsub
              have heq1 : (u : ℂ) * w = 1 := (sub_eq_zero.mp hsub).symm
              have hlt1 := norm_ofReal_mul_lt_one hu.1 hu.2 hw
              rw [heq1, norm_one] at hlt1; exact lt_irrefl _ hlt1
            exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
          (fun m u hu ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hu
            simp only [zero_add, sub_zero, oneSubForm_apply, one_mul, bound]
            have hcoeff := norm_mplFinSum_div_pow_le tl b m
            have hden_ge : 1 - ‖w‖ ≤ ‖1 - (u : ℂ) * w‖ := by
              have h1 : ‖(u : ℂ) * w‖ ≤ ‖w‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
                exact mul_le_of_le_one_left (norm_nonneg w) hu.2
              have h2 := norm_sub_norm_le (1 : ℂ) ((u : ℂ) * w)
              rw [norm_one] at h2; linarith
            have hform_le : ‖(1 : ℂ) / (1 - (u : ℂ) * w)‖ ≤ C_form := by
              rw [norm_div, norm_one, one_div]
              exact inv_anti₀ h1mw hden_ge
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hu.1.le, mul_pow]
            have hu_pow : u ^ (m + 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2
            have huw_nn : 0 ≤ u ^ (m + 1) * ‖w‖ ^ (m + 1) :=
              mul_nonneg (pow_nonneg hu.1.le _) (by positivity)
            have hcf_pos : 0 ≤ (m : ℝ) ^ tl.length * (1 * ‖w‖ ^ (m + 1)) := by positivity
            calc ‖mplFinSum tl m / ((m + 1 : ℂ) ^ b)‖ * (u ^ (m + 1) * ‖w‖ ^ (m + 1)) *
                  ‖(1 : ℂ) / (1 - (u : ℂ) * w)‖ * ‖w‖
                ≤ (m : ℝ) ^ tl.length * (1 * ‖w‖ ^ (m + 1)) * C_form * ‖w‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul
                      (mul_le_mul hcoeff
                        (mul_le_mul_of_nonneg_right hu_pow (by positivity))
                        huw_nn (by positivity))
                      hform_le (norm_nonneg _) hcf_pos)
                    (norm_nonneg w)
              _ = C_form * ‖w‖ ^ 2 * ((m : ℝ) ^ tl.length * ‖w‖ ^ m) := by
                  rw [pow_succ' ‖w‖ m]; ring)
          (fun _ _ ↦ hsb)
          (by dsimp only [bound]; exact intervalIntegrable_const)
          (fun u hu ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hu
            simp only [zero_add, sub_zero]
            exact (summable_norm_mplFinSum_pow (s := tl) (a := b)
              (norm_ofReal_mul_lt_one hu.1.le hu.2 hw)).of_norm.congr fun m ↦ by ring)
        rw [htsum]
        have hstep_eval : ∀ m : ℕ,
            pathIntStep 0 (oneSubForm 1)
              (fun z ↦ (mplFinSum tl m / ((m + 1 : ℂ) ^ b)) * z ^ (m + 1)) w =
              ∑' k : ℕ, (mplFinSum tl m / ((m + 1 : ℂ) ^ b)) *
                (w ^ (m + 1 + k + 1) / (m + 1 + k + 1 : ℂ)) := fun m ↦ by
          rw [pathIntStep_const_mul_left, oneSubForm_def,
            pathIntStep_zero_oneSubForm_pow (by simpa using hw) (m + 1), ← tsum_mul_left]
          exact tsum_congr fun k ↦ by
            simp only [one_pow, one_mul, Nat.cast_add, Nat.cast_one]
        simp_rw [hstep_eval]
        let eP : (ℕ × ℕ) ≃ (Σ N : ℕ, Fin N) :=
          { toFun := fun p ↦ ⟨p.1 + 1 + p.2, ⟨p.1, by omega⟩⟩
            invFun := fun q ↦ (q.2.val, q.1 - 1 - q.2.val)
            left_inv := fun ⟨m, k⟩ ↦ Prod.ext rfl (by dsimp; omega)
            right_inv := fun ⟨N, ⟨m, hm⟩⟩ ↦ by
              have hN : m + 1 + (N - 1 - m) = N := by omega
              exact Sigma.ext hN (Fin.heq_ext_iff hN |>.mpr rfl) }
        let F2 : ℕ × ℕ → ℂ := fun p ↦
          (mplFinSum tl p.1 / ((p.1 + 1 : ℂ) ^ b)) *
            (w ^ (p.1 + 1 + p.2 + 1) / (p.1 + 1 + p.2 + 1 : ℂ))
        have hF2_norm : Summable fun p : ℕ × ℕ ↦ ‖F2 p‖ := by
          have hf1 : Summable fun m : ℕ ↦ ‖(m : ℝ) ^ tl.length * ‖w‖ ^ (m + 1)‖ := by
            have h0 : Summable fun m : ℕ ↦ (m : ℝ) ^ tl.length * ‖w‖ ^ (m + 1) := by
              simpa only [pow_succ', ← mul_assoc, mul_comm _ ‖w‖] using
                (summable_pow_mul_geometric_of_norm_lt_one tl.length (r := ‖w‖)
                  (by rwa [Real.norm_of_nonneg (norm_nonneg w)])).mul_left ‖w‖
            exact h0.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm
          have hf2 : Summable fun k : ℕ ↦ ‖‖w‖ ^ (k + 1)‖ := by
            have h0 : Summable fun k : ℕ ↦ ‖w‖ ^ (k + 1) := by
              simpa only [pow_succ'] using
                (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖
            exact h0.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
            (summable_mul_of_summable_norm hf1 hf2)
          dsimp only [F2]
          have hn2 : ‖((p.1 : ℂ) + 1 + (p.2 : ℂ) + 1)‖ = (p.1 + 1 + p.2 + 1 : ℝ) := by
            rw [show ((p.1 : ℂ) + 1 + (p.2 : ℂ) + 1) = ((p.1 + 1 + p.2 + 1 : ℝ) : ℂ) by
              push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [norm_mul]
          have hc1 := norm_mplFinSum_div_pow_le tl b p.1
          have hc2 : ‖w ^ (p.1 + 1 + p.2 + 1) / ((p.1 : ℂ) + 1 + (p.2 : ℂ) + 1)‖ ≤
              ‖w‖ ^ (p.1 + 1) * ‖w‖ ^ (p.2 + 1) := by
            rw [norm_div, norm_pow, hn2, ← pow_add]
            exact div_le_self (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
          calc ‖mplFinSum tl p.1 / ((p.1 + 1 : ℂ) ^ b)‖ *
                ‖w ^ (p.1 + 1 + p.2 + 1) / ((p.1 : ℂ) + 1 + (p.2 : ℂ) + 1)‖
              ≤ (p.1 : ℝ) ^ tl.length * (‖w‖ ^ (p.1 + 1) * ‖w‖ ^ (p.2 + 1)) :=
                mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
            _ = ((p.1 : ℝ) ^ tl.length * ‖w‖ ^ (p.1 + 1)) * ‖w‖ ^ (p.2 + 1) := by ring
        have hF2_sum : Summable F2 := hF2_norm.of_norm
        rw [← hF2_sum.tsum_prod' fun m ↦ (hF2_norm.comp_injective
          (Prod.mk_right_injective m)).of_norm]
        have hsigma_sum : Summable (fun q : Σ N : ℕ, Fin N ↦ F2 (eP.symm q)) :=
          eP.symm.summable_iff.mpr hF2_sum
        rw [← eP.symm.tsum_eq, hsigma_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
        refine tsum_congr fun N ↦ ?_
        rw [tsum_fintype, mplFinSum_cons_eq_sum_range, ← Fin.sum_univ_eq_sum_range, sum_div,
          sum_mul]
        refine sum_congr rfl fun m _ ↦ ?_
        change F2 ((m : ℕ), N - 1 - (m : ℕ)) = _
        dsimp only [F2]
        have hm := m.isLt
        have hN : (m : ℕ) + 1 + (N - 1 - (m : ℕ)) = N := by omega
        have hNc : ((m : ℕ) : ℂ) + 1 + ((N - 1 - (m : ℕ) : ℕ) : ℂ) + 1 = (N : ℂ) + 1 := by
          exact_mod_cast congrArg (· + 1) hN
        rw [hN, hNc]; ring
    have hcongr := foldl_pathIntStep_congr (a := 0) (b := x)
      (fs₁ := List.replicate (a - 1) invForm) (fs₂ := List.replicate (a - 1) invForm)
      (g₁ := pathIntStep 0 (oneSubForm 1)
        ((singleMplForms rest).foldl (fun g f ↦ pathIntStep 0 f g) (fun _ ↦ 1)))
      (g₂ := fun w ↦ ∑' N : ℕ, (mplFinSum rest N / (N + 1 : ℂ)) * w ^ (N + 1))
      rfl (fun _ _ _ _ _ ↦ rfl)
      (fun v hv ↦ by
        simp only [zero_add, sub_zero]
        exact hseed _ (norm_ofReal_mul_lt_one hv.1 hv.2 hx))
      1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul, zero_add, sub_zero] at hcongr
    rw [hcongr, foldl_invForm_tsum (a - 1) rest.length
      (fun N ↦ mplFinSum rest N / (N + 1 : ℂ))
      (fun N ↦ by simpa only [pow_one] using norm_mplFinSum_div_pow_le rest 1 N) hx,
      multiplePolylog_cons_eq_tsum_mplFinSum a rest hx]
    refine tsum_congr fun N ↦ ?_
    rw [div_div, ← pow_succ' (N + 1 : ℂ) (a - 1), show a - 1 + 1 = a by omega]; ring

/-- For $r$ repeated units, `singleMplForms (List.replicate r 1)` consists of $r$ copies of
`oneSubForm 1`. -/
@[simp, grind =] theorem singleMplForms_replicate_one (r : ℕ) :
    singleMplForms (List.replicate r 1) = List.replicate r (oneSubForm 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, singleMplForms_cons, ih, mplBlockForms_one, ← List.replicate_succ']

/-- Iterated integral of $r$ copies of $\omega_1(t) = \frac{1}{1 - t}$ from $0$ to $z$ on
$\{|z| < 1\}$:
$\int_0^z \frac{dt}{1 - t} \cdots \frac{dt}{1 - t} = \frac{(-\log(1 - z))^r}{r!}$. -/
theorem iteratedIntegral_replicate_oneSubForm_one (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedIntegral 0 z (List.replicate r (oneSubForm 1)) =
      (-Complex.log (1 - z)) ^ r / (r.factorial : ℂ) := by
  rw [← singleMplForms_replicate_one, ← multiplePolylog_eq_iteratedIntegral
    (fun _ hc ↦ by simp [List.eq_of_mem_replicate hc]) hz, multiplePolylog_replicate_one r hz]

/-- Real-argument specialization of the repeated-unit multiple polylogarithm on $(-1, 1)$: for
$r \in \mathbb{N}$ and $|x| < 1$,
$\mathrm{Li}_{\{1\}^r}(x) = \frac{(-1)^r}{r!}\,(\log(1 - x))^r$. -/
theorem multiplePolylog_replicate_one_ofReal (r : ℕ) {x : ℝ} (hx : |x| < 1) :
    multiplePolylog (List.replicate r 1) (x : ℂ) =
      (((-1 : ℝ) ^ r / (r.factorial : ℝ) * (Real.log (1 - x)) ^ r : ℝ) : ℂ) := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h1x : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [multiplePolylog_replicate_one r hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_log h1x, ← neg_one_mul, mul_pow, mul_div_right_comm]
  push_cast; rfl

/-- Concrete depth-$2$ iterated-integral evaluation:
$\int_0^{1/2} \frac{dt}{1 - t}\,\frac{dt}{1 - t} = \frac{(\log(1/2))^2}{2}$. -/
theorem iteratedIntegral_zero_oneHalf_pair_oneSubForm :
    iteratedIntegral 0 (1 / 2 : ℂ) [oneSubForm 1, oneSubForm 1] =
      (Complex.log (1 / 2 : ℂ)) ^ 2 / 2 := by
  have h := iteratedIntegral_replicate_oneSubForm_one 2 (z := (1 / 2 : ℂ)) (by norm_num)
  norm_num [List.replicate] at h ⊢
  linear_combination h

end IteratedIntegralPolylog

end MultipleZeta
