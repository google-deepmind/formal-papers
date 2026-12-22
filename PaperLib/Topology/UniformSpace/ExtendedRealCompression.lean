module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extended-Real Compression, Finiteness Domain, and Euclidean Coordinate Snoc

This module develops bounded order-preserving compression and finiteness-domain convergence upgrades
for functions $u : Z \to \overline{\mathbb{R}}$ taking values in `EReal`, together with canonical
coordinate-concatenation equivalences on Euclidean spaces:

1. **Bounded compression and canonical order-homeomorphism**: the strictly increasing compression
   `erealCompression` mapping $\bot \mapsto -1$, $x \mapsto x / (1 + \lvert x \rvert)$,
   and $\top \mapsto 1$, its inverse `erealDecompression`, the bundled order isomorphism
   `EReal.orderIsoIccNegOneOne` and homeomorphism `EReal.homeomorphIccNegOneOne` onto $[-1, 1]$,
   closed embedding `EReal.isClosedEmbedding_erealCompression`, global $1$-Lipschitz continuity on
   $\mathbb{R}$, quadratic inverse-Lipschitz bounds on $[-M, M]$, tail bounds near $\pm\infty$, and
   upper-truncation comparison via `EReal.truncateTop`.
2. **Finiteness domain and locally uniform `EReal.toReal` convergence**: openness of
   `erealFiniteDomain`, continuity of `EReal.toReal` on `erealFiniteDomain`, uniform finite height
   bounds on compact subsets, and upgrade from compressed uniform convergence to real uniform and
   locally uniform convergence (`tendstoUniformlyOn_toReal_of_erealCompression_tendstoUniformlyOn`,
   `tendstoLocallyUniformlyOn_toReal_erealFiniteDomain`).
3. **Euclidean coordinate concatenation**: canonical linear isometry equivalence
   `EuclideanSpace.snocLinearIsometryEquiv` and homeomorphism `EuclideanSpace.snocHomeomorph`
   identifying `EuclideanSpace ℝ (Fin n) × ℝ` with `EuclideanSpace ℝ (Fin (n + 1))` via
   `Fin.snoc`.

## Main declarations

* `erealCompression`, `erealDecompression`, `EReal.orderIsoIccNegOneOne`,
  `EReal.homeomorphIccNegOneOne`, `EReal.isClosedEmbedding_erealCompression`, `EReal.truncateTop`
* `erealFiniteDomain`, `isOpen_erealFiniteDomain`,
  `tendstoUniformlyOn_toReal_of_erealCompression_tendstoUniformlyOn`,
  `tendstoLocallyUniformlyOn_toReal_erealFiniteDomain`,
  `exists_mem_and_notMem_erealFiniteDomain_real`
* `EuclideanSpace.snocLinearIsometryEquiv`, `EuclideanSpace.snocHomeomorph`,
  `snocHomeomorph_eq_snocLinearIsometryEquiv`,
  `snocHomeomorph_symm_eq_snocLinearIsometryEquiv_symm`

## References

* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley,
  1966.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN 0-13-181629-2.
* Wolfgang Maurer, *$H^\alpha$-flow of mean convex, complete graphical hypersurfaces*,
  arXiv:2104.00047 (2021) (source licensed under CC BY 4.0).
-/

public section

section ExtendedRealCompression

open Set Filter Topology

/-- Bounded order-preserving compression of the extended real line `EReal` onto $[-1, 1] \subset
\mathbb{R}$, sending $\bot \mapsto -1$, a finite real $x \mapsto x / (1 + \lvert x \rvert)$, and
$\top \mapsto 1$. -/
@[expose] noncomputable def erealCompression (y : EReal) : ℝ :=
  EReal.rec (-1) (fun x : ℝ ↦ x / (1 + |x|)) 1 y

/-- Definitional unfolding of `erealCompression`. -/
lemma erealCompression_def (y : EReal) :
    erealCompression y = EReal.rec (-1) (fun x : ℝ ↦ x / (1 + |x|)) 1 y := rfl

/-- Value of `erealCompression` at $\bot$. -/
@[simp, grind =] lemma erealCompression_bot : erealCompression ⊥ = -1 := rfl

/-- Value of `erealCompression` on a finite real number $x$. -/
@[simp, grind =] lemma erealCompression_coe (x : ℝ) :
    erealCompression (x : EReal) = x / (1 + |x|) := rfl

/-- Value of `erealCompression` at $\top$. -/
@[simp, grind =] lemma erealCompression_top : erealCompression ⊤ = 1 := rfl

private lemma one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by
  linarith [abs_nonneg x]

/-- For every real $x$, $\lvert \mathrm{erealCompression}(x) \rvert < 1$. -/
lemma abs_erealCompression_coe_lt_one (x : ℝ) : |erealCompression (x : EReal)| < 1 := by
  rw [erealCompression_coe, abs_div, abs_of_pos (one_add_abs_pos x),
    div_lt_one (one_add_abs_pos x)]; linarith

/-- For every real $x$, `erealCompression` maps $x$ into the open interval $(-1, 1)$. -/
lemma erealCompression_coe_mem_Ioo (x : ℝ) :
    erealCompression (x : EReal) ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_erealCompression_coe_lt_one x)

/-- For every extended real $y$, `erealCompression` maps $y$ into $[-1, 1]$. -/
lemma erealCompression_mem_Icc (y : EReal) : erealCompression y ∈ Icc (-1 : ℝ) 1 := by
  induction y using EReal.rec with
  | bot => simp
  | coe x => exact Ioo_subset_Icc_self (erealCompression_coe_mem_Ioo x)
  | top => simp

/-- Value of `erealCompression` at $0$. -/
@[simp, grind =] lemma erealCompression_zero : erealCompression 0 = 0 := by
  simpa using erealCompression_coe 0

/-- Oddness of `erealCompression` on `EReal`. -/
lemma erealCompression_neg (y : EReal) : erealCompression (-y) = -erealCompression y := by
  induction y using EReal.rec <;> simp [← EReal.coe_neg, abs_neg, neg_div]

/-- Strict monotonicity of `erealCompression` restricted to finite reals. -/
lemma strictMono_erealCompression_coe :
    StrictMono (fun x : ℝ ↦ erealCompression (x : EReal)) := by
  intro x y hxy; dsimp only; by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy.le
    rw [erealCompression_coe, erealCompression_coe, abs_of_nonneg hx, abs_of_nonneg hy,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · push Not at hx
    by_cases hy : 0 ≤ y
    · have hneg : x / (1 + |x|) < 0 := div_neg_of_neg_of_pos hx (one_add_abs_pos x)
      have hnonneg : 0 ≤ y / (1 + |y|) := div_nonneg hy (one_add_abs_pos y).le
      simpa using hneg.trans_le hnonneg
    · push Not at hy
      rw [erealCompression_coe, erealCompression_coe, abs_of_neg hx, abs_of_neg hy,
        ← sub_eq_add_neg, ← sub_eq_add_neg, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith

/-- The extended-real compression `erealCompression` is strictly increasing on `EReal`. -/
theorem strictMono_erealCompression : StrictMono erealCompression := by
  intro a b hab
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl _ hab).elim
    | coe y => exact (erealCompression_coe_mem_Ioo y).1
    | top => norm_num [erealCompression_bot, erealCompression_top]
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y => exact strictMono_erealCompression_coe (EReal.coe_lt_coe_iff.mp hab)
    | top => exact (erealCompression_coe_mem_Ioo x).2
  | top => exact (not_top_lt hab).elim

/-- Monotonicity of `erealCompression` on `EReal`. -/
lemma monotone_erealCompression : Monotone erealCompression :=
  strictMono_erealCompression.monotone

/-- `erealCompression y` lies in $(-1, 1)$ iff $y$ is finite ($y \ne \bot$ and $y \ne \top$). -/
lemma erealCompression_mem_Ioo_iff (y : EReal) :
    erealCompression y ∈ Ioo (-1 : ℝ) 1 ↔ y ≠ ⊥ ∧ y ≠ ⊤ := by
  induction y using EReal.rec with
  | bot => simp
  | coe x => exact ⟨fun _ ↦ ⟨EReal.coe_ne_bot x, EReal.coe_ne_top x⟩,
      fun _ ↦ erealCompression_coe_mem_Ioo x⟩
  | top => simp

/-- Characterization of $\top$ by `erealCompression` attaining its upper endpoint $1$. -/
@[simp, grind =] theorem erealCompression_eq_one_iff (y : EReal) :
    erealCompression y = 1 ↔ y = ⊤ :=
  ⟨fun h ↦ strictMono_erealCompression.injective (h.trans erealCompression_top.symm),
    fun h ↦ h ▸ erealCompression_top⟩

/-- Characterization of $\bot$ by `erealCompression` attaining its lower endpoint $-1$. -/
@[simp, grind =] theorem erealCompression_eq_neg_one_iff (y : EReal) :
    erealCompression y = -1 ↔ y = ⊥ :=
  ⟨fun h ↦ strictMono_erealCompression.injective (h.trans erealCompression_bot.symm),
    fun h ↦ h ▸ erealCompression_bot⟩

/-- Explicit decompression map $\mathbb{R} \to \mathrm{EReal}$ inverting `erealCompression` on
$[-1, 1]$ by sending $(-\infty, -1] \mapsto \bot$, $[1, \infty) \mapsto \top$, and
$s \in (-1, 1) \mapsto s / (1 - \lvert s \rvert)$. -/
@[expose] noncomputable def erealDecompression (s : ℝ) : EReal :=
  if s ≤ -1 then ⊥ else if 1 ≤ s then ⊤ else ((s / (1 - |s|) : ℝ) : EReal)

/-- Definitional unfolding of `erealDecompression`. -/
lemma erealDecompression_def (s : ℝ) :
    erealDecompression s =
      if s ≤ -1 then ⊥ else if 1 ≤ s then ⊤ else ((s / (1 - |s|) : ℝ) : EReal) := rfl

/-- For $s \le -1$, `erealDecompression` evaluates to $\bot$. -/
lemma erealDecompression_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : erealDecompression s = ⊥ := by
  rw [erealDecompression_def, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

/-- For $1 \le s$, `erealDecompression` evaluates to $\top$. -/
lemma erealDecompression_of_one_le {s : ℝ} (hs : 1 ≤ s) : erealDecompression s = ⊤ := by
  have hnot : ¬ s ≤ -1 := by linarith
  rw [erealDecompression_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

/-- Value of `erealDecompression` at $-1$. -/
@[simp, grind =] lemma erealDecompression_neg_one : erealDecompression (-1) = ⊥ :=
  erealDecompression_of_le_neg_one le_rfl

/-- Value of `erealDecompression` at $1$. -/
@[simp, grind =] lemma erealDecompression_one : erealDecompression 1 = ⊤ :=
  erealDecompression_of_one_le le_rfl

/-- Formula for `erealDecompression` on the open interval $(-1, 1)$. -/
lemma erealDecompression_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    erealDecompression s = ((s / (1 - |s|) : ℝ) : EReal) := by
  simp [erealDecompression_def, not_le.mpr hs.1, not_le.mpr hs.2]

/-- Value of `erealDecompression` at $0$. -/
@[simp, grind =] lemma erealDecompression_zero : erealDecompression 0 = 0 := by
  rw [erealDecompression_of_mem_Ioo ⟨by norm_num, by norm_num⟩]; simp

/-- `erealDecompression` is a left inverse to `erealCompression` on `EReal`. -/
@[simp, grind =]
lemma erealDecompression_erealCompression (y : EReal) :
    erealDecompression (erealCompression y) = y := by
  induction y using EReal.rec with
  | bot => simp [erealDecompression_def]
  | coe x =>
    rw [erealDecompression_of_mem_Ioo (erealCompression_coe_mem_Ioo x), EReal.coe_eq_coe_iff,
      erealCompression_coe]
    have hpos : 0 < 1 + |x| := one_add_abs_pos x
    have hsub : 1 - |x / (1 + |x|)| = 1 / (1 + |x|) := by
      rw [abs_div, abs_of_pos hpos]; field_simp; ring
    rw [hsub]; field_simp
  | top => norm_num [erealDecompression_def]

/-- `erealDecompression` is a right inverse to `erealCompression` on $[-1, 1]$. -/
lemma erealCompression_erealDecompression {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    erealCompression (erealDecompression s) = s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · simp
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp
    · rw [erealDecompression_of_mem_Ioo ⟨hgt, hlt⟩, erealCompression_coe]
      have hpos : 0 < 1 - |s| := sub_pos.mpr (abs_lt.mpr ⟨hgt, hlt⟩)
      have habs : 1 + |s / (1 - |s|)| = 1 / (1 - |s|) := by
        rw [abs_div, abs_of_pos hpos]; field_simp; ring
      rw [habs]; field_simp

/-- Canonical order isomorphism between `EReal` and $[-1, 1] \subset \mathbb{R}$ induced by
`erealCompression` and `erealDecompression`. -/
@[expose] noncomputable def EReal.orderIsoIccNegOneOne : EReal ≃o Icc (-1 : ℝ) 1 :=
  StrictMono.orderIsoOfRightInverse
    (fun y ↦ ⟨erealCompression y, erealCompression_mem_Icc y⟩)
    (fun _ _ h ↦ strictMono_erealCompression h)
    (fun s ↦ erealDecompression s.val)
    (fun s ↦ Subtype.ext (erealCompression_erealDecompression s.property))

/-- Definitional unfolding of `EReal.orderIsoIccNegOneOne`. -/
lemma EReal.orderIsoIccNegOneOne_def :
    EReal.orderIsoIccNegOneOne =
      StrictMono.orderIsoOfRightInverse
        (fun y ↦ ⟨erealCompression y, erealCompression_mem_Icc y⟩)
        (fun _ _ h ↦ strictMono_erealCompression h)
        (fun s ↦ erealDecompression s.val)
        (fun s ↦ Subtype.ext (erealCompression_erealDecompression s.property)) := rfl

/-- Underlying real value of `EReal.orderIsoIccNegOneOne`. -/
@[simp, grind =] lemma EReal.coe_orderIsoIccNegOneOne_apply (y : EReal) :
    (EReal.orderIsoIccNegOneOne y : ℝ) = erealCompression y := rfl

/-- Evaluation of the inverse of `EReal.orderIsoIccNegOneOne`. -/
@[simp, grind =] lemma EReal.orderIsoIccNegOneOne_symm_apply (s : Icc (-1 : ℝ) 1) :
    EReal.orderIsoIccNegOneOne.symm s = erealDecompression s.val := by
  apply EReal.orderIsoIccNegOneOne.injective; ext
  simp [EReal.coe_orderIsoIccNegOneOne_apply, erealCompression_erealDecompression s.property]

/-- Canonical order-preserving homeomorphism between `EReal` and $[-1, 1] \subset \mathbb{R}$. -/
@[expose] noncomputable def EReal.homeomorphIccNegOneOne : EReal ≃ₜ Icc (-1 : ℝ) 1 :=
  EReal.orderIsoIccNegOneOne.toHomeomorph

/-- Definitional unfolding of `EReal.homeomorphIccNegOneOne`. -/
lemma EReal.homeomorphIccNegOneOne_def :
    EReal.homeomorphIccNegOneOne = EReal.orderIsoIccNegOneOne.toHomeomorph := rfl

/-- Underlying real value of `EReal.homeomorphIccNegOneOne`. -/
@[simp, grind =] lemma EReal.coe_homeomorphIccNegOneOne_apply (y : EReal) :
    (EReal.homeomorphIccNegOneOne y : ℝ) = erealCompression y := rfl

/-- Evaluation of the inverse of `EReal.homeomorphIccNegOneOne`. -/
@[simp, grind =] lemma EReal.homeomorphIccNegOneOne_symm_apply (s : Icc (-1 : ℝ) 1) :
    EReal.homeomorphIccNegOneOne.symm s = erealDecompression s.val :=
  EReal.orderIsoIccNegOneOne_symm_apply s

/-- The bounded compression `erealCompression` is continuous. -/
theorem continuous_erealCompression : Continuous erealCompression :=
  (funext EReal.coe_homeomorphIccNegOneOne_apply) ▸
    continuous_subtypeVal.comp EReal.homeomorphIccNegOneOne.continuous

/-- The bounded compression `erealCompression` is a closed topological embedding. -/
theorem EReal.isClosedEmbedding_erealCompression : IsClosedEmbedding erealCompression :=
  isClosed_Icc.isClosedEmbedding_subtypeVal.comp EReal.homeomorphIccNegOneOne.isClosedEmbedding

/-- The range of `erealCompression` is the closed interval $[-1, 1]$. -/
theorem range_erealCompression : range erealCompression = Icc (-1 : ℝ) 1 := by
  ext s; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (erealDecompression_erealCompression y ▸
    erealCompression_mem_Icc y), fun hs ↦ ⟨erealDecompression s,
      erealCompression_erealDecompression hs⟩⟩

/-- On $\mathbb{R}$, the compression $x \mapsto x / (1 + \lvert x \rvert)$ is $1$-Lipschitz:
$\lvert \mathrm{erealCompression}(x) - \mathrm{erealCompression}(y) \rvert
\le \lvert x - y \rvert$. -/
theorem abs_erealCompression_coe_sub_le (x y : ℝ) :
    |erealCompression (x : EReal) - erealCompression (y : EReal)| ≤ |x - y| := by
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      erealCompression (b : EReal) - erealCompression (a : EReal) ≤ b - a := by
    intro a b ha hab
    have ha1 : 0 < 1 + a := by linarith
    have hb1 : 0 < 1 + b := by linarith
    have hdiff : b / (1 + b) - a / (1 + a) = (b - a) / ((1 + a) * (1 + b)) := by field_simp; ring
    have hprod : 1 ≤ (1 + a) * (1 + b) := by nlinarith
    rw [erealCompression_coe, erealCompression_coe, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab),
      hdiff, div_le_iff₀ (mul_pos ha1 hb1)]; nlinarith
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  have hmono := monotone_erealCompression (EReal.coe_le_coe hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  by_cases hx : 0 ≤ x
  · exact hnonneg hx hxy
  · push Not at hx; by_cases hy : 0 ≤ y
    · rw [erealCompression_coe, erealCompression_coe, abs_of_neg hx, abs_of_nonneg hy,
        ← sub_eq_add_neg]
      have hsp : y / (1 + y) - x / (1 - x) = y / (1 + y) + (-x) / (1 - x) := by ring
      linarith [div_le_self hy (by linarith : 1 ≤ 1 + y),
        div_le_self (by linarith : 0 ≤ -x) (by linarith : 1 ≤ 1 - x), hsp]
    · push Not at hy
      have h := hnonneg (by linarith : 0 ≤ -y) (by linarith : -y ≤ -x)
      rwa [EReal.coe_neg, EReal.coe_neg, erealCompression_neg, erealCompression_neg,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (-x),
        ← sub_eq_add_neg] at h

/-- The restriction of `erealCompression` to $\mathbb{R}$ is $1$-Lipschitz. -/
theorem lipschitzWith_erealCompression_coe :
    LipschitzWith 1 (fun x : ℝ ↦ erealCompression (x : EReal)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_erealCompression_coe_sub_le x y

/-- Quadratic inverse-Lipschitz estimate for `erealCompression` on $[-M, M]$: for $M \ge 0$ and
$\lvert x \rvert, \lvert y \rvert \le M$,
$\lvert x - y \rvert \le (1 + M)^2
\lvert \mathrm{erealCompression}(x) - \mathrm{erealCompression}(y) \rvert$. -/
theorem abs_sub_le_sq_mul_abs_erealCompression_sub {M x y : ℝ} (hM : 0 ≤ M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x - y| ≤ (1 + M) ^ 2 * |erealCompression (x : EReal) - erealCompression (y : EReal)| := by
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ M →
      b - a ≤ (1 + M) ^ 2 * (erealCompression (b : EReal) - erealCompression (a : EReal)) := by
    intro a b ha hab hbM
    have ha1 : 0 < 1 + a := by linarith
    have hb1 : 0 < 1 + b := by linarith
    have hdiff : b / (1 + b) - a / (1 + a) = (b - a) / ((1 + a) * (1 + b)) := by field_simp; ring
    have hprod : (1 + a) * (1 + b) ≤ (1 + M) ^ 2 := by nlinarith
    rw [erealCompression_coe, erealCompression_coe, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab),
      hdiff, mul_div_assoc', le_div_iff₀ (mul_pos ha1 hb1)]; nlinarith
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (erealCompression (x : EReal))]
    exact this hy hx (le_of_not_ge hxy)
  have hmono := monotone_erealCompression (EReal.coe_le_coe hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
  by_cases hx0 : 0 ≤ x
  · exact hnonneg hx0 hxy ((le_abs_self y).trans hy)
  · push Not at hx0; have hxM : -x ≤ M := (neg_le_abs x).trans hx; by_cases hy0 : 0 ≤ y
    · have hyM : y ≤ M := (le_abs_self y).trans hy
      rw [erealCompression_coe, erealCompression_coe, abs_of_neg hx0, abs_of_nonneg hy0,
        ← sub_eq_add_neg]
      have hsp1 : (y - x) / (1 + M) = y / (1 + M) + (-x) / (1 + M) := by ring
      have hsp2 : y / (1 + y) - x / (1 - x) = y / (1 + y) + (-x) / (1 - x) := by ring
      have hsum : (y - x) / (1 + M) ≤ y / (1 + y) - x / (1 - x) := by
        linarith [div_le_div_of_nonneg_left hy0 (by linarith : 0 < 1 + y)
            (by linarith : 1 + y ≤ 1 + M),
          div_le_div_of_nonneg_left (by linarith : 0 ≤ -x) (by linarith : 0 < 1 - x)
            (by linarith : 1 - x ≤ 1 + M), hsp1, hsp2]
      have hsq_eq : (1 + M) ^ 2 * ((y - x) / (1 + M)) = (1 + M) * (y - x) := by
        have hposM : 0 < 1 + M := by linarith
        field_simp [hposM.ne']
      have hsq : y - x ≤ (1 + M) ^ 2 * ((y - x) / (1 + M)) := by rw [hsq_eq]; nlinarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    · push Not at hy0
      have h := hnonneg (by linarith : 0 ≤ -y) (by linarith : -y ≤ -x) hxM
      rw [EReal.coe_neg, EReal.coe_neg, erealCompression_neg, erealCompression_neg] at h
      linarith

/-- Upper tail estimate for `erealCompression` near $\top$: for $M \ge 0$ and $y \ge M$ in `EReal`,
$\lvert 1 - \mathrm{erealCompression}(y) \rvert \le 1 / (1 + M)$. -/
theorem abs_one_sub_erealCompression_le {M : ℝ} (hM : 0 ≤ M) {y : EReal}
    (hy : (M : EReal) ≤ y) :
    |1 - erealCompression y| ≤ 1 / (1 + M) := by
  have hle : erealCompression (M : EReal) ≤ erealCompression y :=
    monotone_erealCompression hy
  have h1 : erealCompression y ≤ 1 := (erealCompression_mem_Icc y).2
  have hpos : 0 < 1 + M := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  calc
    1 - erealCompression y ≤ 1 - erealCompression (M : EReal) := sub_le_sub_left hle 1
    _ = 1 - M / (1 + M) := by rw [erealCompression_coe, abs_of_nonneg hM]
    _ = 1 / (1 + M) := by field_simp; ring

/-- Lower tail estimate for `erealCompression` near $\bot$: for $M \ge 0$ and $y \le -M$ in `EReal`,
$\lvert \mathrm{erealCompression}(y) + 1 \rvert \le 1 / (1 + M)$. -/
theorem abs_erealCompression_add_one_le {M : ℝ} (hM : 0 ≤ M) {y : EReal}
    (hy : y ≤ ((-M : ℝ) : EReal)) :
    |erealCompression y + 1| ≤ 1 / (1 + M) := by
  have hneg : (M : EReal) ≤ -y := by
    have := EReal.neg_le_neg_iff.mpr hy
    rwa [EReal.coe_neg, neg_neg] at this
  have h := abs_one_sub_erealCompression_le hM hneg
  rwa [erealCompression_neg, sub_neg_eq_add, add_comm] at h

/-- Real upper truncation of an extended real number at height $M \in \mathbb{R}$, defined as
$(\min(y, M)).\mathrm{toReal}$. -/
@[expose] noncomputable def EReal.truncateTop (M : ℝ) (y : EReal) : ℝ :=
  (min y (M : EReal)).toReal

/-- Definitional unfolding of `EReal.truncateTop`. -/
lemma EReal.truncateTop_def (M : ℝ) (y : EReal) :
    EReal.truncateTop M y = (min y (M : EReal)).toReal := rfl

/-- On a finite real number $x$, `EReal.truncateTop` evaluates to $\min(x, M)$. -/
@[simp, grind =]
lemma EReal.truncateTop_coe (M x : ℝ) : EReal.truncateTop M (x : EReal) = min x M := by
  rw [EReal.truncateTop_def, ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]

/-- At $\bot$, `EReal.truncateTop` evaluates to $0$. -/
@[simp, grind =]
lemma EReal.truncateTop_bot (M : ℝ) : EReal.truncateTop M ⊥ = 0 := by
  rw [EReal.truncateTop_def, bot_inf_eq, EReal.toReal_bot]

/-- When $y \ge M$ in `EReal`, `EReal.truncateTop` evaluates to $M$. -/
lemma EReal.truncateTop_of_ge {M : ℝ} {y : EReal} (hy : (M : EReal) ≤ y) :
    EReal.truncateTop M y = M := by
  rw [EReal.truncateTop_def, min_eq_right hy, EReal.toReal_coe]

/-- At $\top$, `EReal.truncateTop` evaluates to the truncation height $M$. -/
@[simp, grind =] theorem EReal.truncateTop_top (M : ℝ) : EReal.truncateTop M ⊤ = M :=
  EReal.truncateTop_of_ge le_top

/-- When $y \le M$ in `EReal`, `EReal.truncateTop` evaluates to `y.toReal`. -/
lemma EReal.truncateTop_eq_toReal_of_le {M : ℝ} {y : EReal} (hy : y ≤ (M : EReal)) :
    EReal.truncateTop M y = y.toReal := by rw [EReal.truncateTop_def, min_eq_left hy]

/-- Comparison between `erealCompression` differences and upper-truncated real differences:
for $M \ge 0$ and $y_1, y_2 \ge -M$ in `EReal`,
$\lvert \mathrm{erealCompression}(y_1) - \mathrm{erealCompression}(y_2) \rvert \le
\lvert \mathrm{truncateTop}_M(y_1) - \mathrm{truncateTop}_M(y_2) \rvert + 1 / (1 + M)$. -/
theorem abs_erealCompression_sub_le_truncateTop {M : ℝ} (hM : 0 ≤ M) {y₁ y₂ : EReal}
    (h₁ : ((-M : ℝ) : EReal) ≤ y₁) (h₂ : ((-M : ℝ) : EReal) ≤ y₂) :
    |erealCompression y₁ - erealCompression y₂| ≤
      |EReal.truncateTop M y₁ - EReal.truncateTop M y₂| + 1 / (1 + M) := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [abs_sub_comm, abs_sub_comm (EReal.truncateTop M y₁)]
    exact this h₂ h₁ (le_of_not_ge hle)
  have hpos : 0 < 1 / (1 + M) := by positivity
  have hb₁ : y₁ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) h₁
  by_cases hy₂M : y₂ ≤ (M : EReal)
  · have hy₁M : y₁ ≤ (M : EReal) := hle.trans hy₂M
    lift y₁ to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) hy₁M, hb₁⟩
    lift y₂ to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) hy₂M,
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-M)) h₂⟩
    have h₁' : y₁ ≤ M := EReal.coe_le_coe_iff.mp hy₁M
    have h₂' : y₂ ≤ M := EReal.coe_le_coe_iff.mp hy₂M
    rw [EReal.truncateTop_eq_toReal_of_le hy₁M, EReal.truncateTop_eq_toReal_of_le hy₂M,
      EReal.toReal_coe, EReal.toReal_coe]
    linarith [abs_erealCompression_coe_sub_le y₁ y₂]
  · push Not at hy₂M
    by_cases hy₁M : (M : EReal) ≤ y₁
    · have hc₁ := (erealCompression_mem_Icc y₁).2
      have hc₂ := (erealCompression_mem_Icc y₂).2
      have ht₁ := abs_one_sub_erealCompression_le hM hy₁M
      have ht₂ := abs_one_sub_erealCompression_le hM hy₂M.le
      rw [abs_of_nonneg (sub_nonneg.mpr hc₁)] at ht₁
      rw [abs_of_nonneg (sub_nonneg.mpr hc₂)] at ht₂
      have hmono : erealCompression y₁ ≤ erealCompression y₂ :=
        monotone_erealCompression hle
      rw [EReal.truncateTop_of_ge hy₁M, EReal.truncateTop_of_ge hy₂M.le, sub_self, abs_zero,
        zero_add, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
      linarith
    · push Not at hy₁M
      lift y₁ to ℝ using ⟨ne_top_of_lt hy₁M, hb₁⟩
      have hy₁' : y₁ ≤ M := EReal.coe_le_coe_iff.mp hy₁M.le
      have hmono₁ : erealCompression (y₁ : EReal) ≤ erealCompression (M : EReal) :=
        monotone_erealCompression hy₁M.le
      have hmono₂ : erealCompression (M : EReal) ≤ erealCompression y₂ :=
        monotone_erealCompression hy₂M.le
      have hmono : erealCompression (y₁ : EReal) ≤ erealCompression y₂ := hmono₁.trans hmono₂
      have hlip := abs_erealCompression_coe_sub_le y₁ M
      have htail := abs_one_sub_erealCompression_le hM (le_rfl : (M : EReal) ≤ M)
      have hcM := (erealCompression_mem_Icc (M : EReal)).2
      have hc₂ := (erealCompression_mem_Icc y₂).2
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub, EReal.truncateTop_coe,
        min_eq_left hy₁', EReal.truncateTop_of_ge hy₂M.le]
      rw [abs_of_nonpos (sub_nonpos.mpr hmono₁), neg_sub] at hlip
      rw [abs_of_nonneg (sub_nonneg.mpr hcM)] at htail
      linarith

end ExtendedRealCompression

section FinitenessDomain

open Set Filter Topology

/-- The finiteness domain $\{z \in Z \mid u(z) \ne \bot \wedge u(z) \ne \top\}$ of
$u : Z \to \mathrm{EReal}$. -/
@[expose] def erealFiniteDomain {Z : Type*} (u : Z → EReal) : Set Z :=
  {z : Z | u z ≠ ⊥ ∧ u z ≠ ⊤}

/-- Definitional unfolding of `erealFiniteDomain`. -/
lemma erealFiniteDomain_def {Z : Type*} (u : Z → EReal) :
    erealFiniteDomain u = {z : Z | u z ≠ ⊥ ∧ u z ≠ ⊤} := rfl

/-- Membership characterization for `erealFiniteDomain`. -/
@[simp, grind =] lemma mem_erealFiniteDomain_iff {Z : Type*} {u : Z → EReal} {z : Z} :
    z ∈ erealFiniteDomain u ↔ u z ≠ ⊥ ∧ u z ≠ ⊤ := Iff.rfl

/-- When $u > \bot$ everywhere, `erealFiniteDomain` coincides with $\{z \mid u(z) < \top\}$. -/
lemma erealFiniteDomain_eq_lt_top_of_bot_lt {Z : Type*} {u : Z → EReal} (h : ∀ z, ⊥ < u z) :
    erealFiniteDomain u = {z : Z | u z < ⊤} := by
  ext z; simp [mem_erealFiniteDomain_iff, (h z).ne', lt_top_iff_ne_top]

/-- When $u \ge 0$ everywhere, `erealFiniteDomain` coincides with $\{z \mid u(z) < \top\}$. -/
theorem erealFiniteDomain_eq_lt_top_of_nonneg {Z : Type*} {u : Z → EReal}
    (h : ∀ z, (0 : EReal) ≤ u z) : erealFiniteDomain u = {z : Z | u z < ⊤} :=
  erealFiniteDomain_eq_lt_top_of_bot_lt fun z ↦ (EReal.bot_lt_coe 0).trans_le (h z)

/-- Coercing `(u z).toReal` back to `EReal` recovers `u z` on `erealFiniteDomain`. -/
lemma coe_toReal_of_mem_erealFiniteDomain {Z : Type*} {u : Z → EReal} {z : Z}
    (hz : z ∈ erealFiniteDomain u) : ((u z).toReal : EReal) = u z := EReal.coe_toReal hz.2 hz.1

/-- Characterization of `erealFiniteDomain` as the preimage of $(-1, 1)$ under
`erealCompression ∘ u`. -/
lemma erealFiniteDomain_eq_preimage {Z : Type*} (u : Z → EReal) :
    erealFiniteDomain u = (fun z ↦ erealCompression (u z)) ⁻¹' Ioo (-1 : ℝ) 1 :=
  Set.ext fun z ↦ (erealCompression_mem_Ioo_iff (u z)).symm

/-- For continuous $u : Z \to \mathrm{EReal}$, `erealFiniteDomain` is open in $Z$. -/
theorem isOpen_erealFiniteDomain {Z : Type*} [TopologicalSpace Z] {u : Z → EReal}
    (hu : Continuous u) : IsOpen (erealFiniteDomain u) :=
  erealFiniteDomain_eq_preimage u ▸ isOpen_Ioo.preimage (continuous_erealCompression.comp hu)

/-- For continuous $u : Z \to \mathrm{EReal}$, $z \mapsto (u(z)).\mathrm{toReal}$ is continuous on
`erealFiniteDomain`. -/
theorem continuousOn_toReal_erealFiniteDomain {Z : Type*} [TopologicalSpace Z] {u : Z → EReal}
    (hu : Continuous u) : ContinuousOn (fun z ↦ (u z).toReal) (erealFiniteDomain u) :=
  EReal.continuousOn_toReal.comp hu.continuousOn fun _ hz ↦ by simp [hz.1, hz.2]

private lemma abs_toReal_le_of_abs_erealCompression_le {y : EReal} {r : ℝ} (hr1 : r < 1)
    (hy : |erealCompression y| ≤ r) : |y.toReal| ≤ r / (1 - r) := by
  have hmem := (erealCompression_mem_Ioo_iff y).mp (abs_lt.mp (hy.trans_lt hr1))
  lift y to ℝ using ⟨hmem.2, hmem.1⟩
  rw [EReal.toReal_coe, le_div_iff₀ (sub_pos.mpr hr1)]
  rw [erealCompression_coe, abs_div, abs_of_pos (one_add_abs_pos y),
    div_le_iff₀ (one_add_abs_pos y)] at hy; linarith

/-- On compact $K \subseteq \mathrm{erealFiniteDomain}(u_{\mathrm{lim}})$, uniform convergence of
`erealCompression` implies eventual finiteness and a uniform absolute bound on `EReal.toReal`. -/
theorem exists_eventually_abs_toReal_le_of_erealCompression_tendstoUniformlyOn
    {Z : Type*} [TopologicalSpace Z] {u : ℕ → Z → EReal} {uLim : Z → EReal} {K : Set Z}
    (hKc : IsCompact K) (hKΩ : K ⊆ erealFiniteDomain uLim) (huLim : ContinuousOn uLim K)
    (hunif : TendstoUniformlyOn (fun l z ↦ erealCompression (u l z))
      (fun z ↦ erealCompression (uLim z)) atTop K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ l in atTop, ∀ z ∈ K,
      z ∈ erealFiniteDomain (u l) ∧ |(u l z).toReal| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ _ hz ↦ hz.elim⟩
  · obtain ⟨z₀, hz₀K, hz₀_max⟩ :=
      hKc.exists_isMaxOn hKne (continuous_erealCompression.comp_continuousOn huLim).abs
    set c : ℝ := |erealCompression (uLim z₀)|
    have hc0 : 0 ≤ c := abs_nonneg _
    have hc1 : c < 1 := abs_lt.mpr ((erealCompression_mem_Ioo_iff (uLim z₀)).mpr (hKΩ hz₀K))
    set r : ℝ := (1 + c) / 2 with hr_def
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r < 1 := by linarith
    refine ⟨r / (1 - r), div_nonneg hr0 (sub_nonneg.mpr hr1.le), ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (r - c) (by linarith)] with l hl z hzK
    have hcz : |erealCompression (uLim z)| ≤ c := hz₀_max hzK
    have hdiff : |erealCompression (u l z) - erealCompression (uLim z)| < r - c := by
      simpa [Real.dist_eq, abs_sub_comm] using hl z hzK
    have habs_le : |erealCompression (u l z)| ≤ r := by
      have htri := abs_add_le (erealCompression (u l z) - erealCompression (uLim z))
        (erealCompression (uLim z))
      rw [sub_add_cancel] at htri; linarith
    exact ⟨(erealCompression_mem_Ioo_iff (u l z)).mp (abs_lt.mp (habs_le.trans_lt hr1)),
      abs_toReal_le_of_abs_erealCompression_le hr1 habs_le⟩

/-- **Upgrade from Compressed Uniform Convergence to Real Uniform Convergence on Compact Subsets
of the Finiteness Domain**: if $K \subseteq \mathrm{erealFiniteDomain}(u_{\mathrm{lim}})$ is
compact, $u_{\mathrm{lim}}$ is continuous on $K$, and $\mathrm{erealCompression} \circ u_l$
converges uniformly on $K$ to $\mathrm{erealCompression} \circ u_{\mathrm{lim}}$, then
$(u_l(\cdot)).\mathrm{toReal} \to (u_{\mathrm{lim}}(\cdot)).\mathrm{toReal}$ uniformly on $K$. -/
theorem tendstoUniformlyOn_toReal_of_erealCompression_tendstoUniformlyOn
    {Z : Type*} [TopologicalSpace Z] {u : ℕ → Z → EReal} {uLim : Z → EReal} {K : Set Z}
    (hKc : IsCompact K) (hKΩ : K ⊆ erealFiniteDomain uLim) (huLim : ContinuousOn uLim K)
    (hunif : TendstoUniformlyOn (fun l z ↦ erealCompression (u l z))
      (fun z ↦ erealCompression (uLim z)) atTop K) :
    TendstoUniformlyOn (fun l z ↦ (u l z).toReal) (fun z ↦ (uLim z).toReal) atTop K := by
  obtain ⟨M₀, hM₀, hev₀⟩ :=
    exists_eventually_abs_toReal_le_of_erealCompression_tendstoUniformlyOn hKc hKΩ huLim hunif
  obtain ⟨M₁, _, hev₁⟩ :=
    exists_eventually_abs_toReal_le_of_erealCompression_tendstoUniformlyOn
      (u := fun _ ↦ uLim) hKc hKΩ huLim
      (fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu)
  obtain ⟨l₁, hl₁⟩ := hev₁.exists; set M : ℝ := max M₀ M₁
  have hM : 0 ≤ M := le_trans hM₀ (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hden : 0 < (1 + M) ^ 2 + 1 := by positivity
  set δ : ℝ := ε / ((1 + M) ^ 2 + 1)
  filter_upwards [hev₀, Metric.tendstoUniformlyOn_iff.mp hunif δ (div_pos hε hden)]
    with l hl_fin hl_δ z hzK
  obtain ⟨hz_fin_l, hz_abs_l⟩ := hl_fin z hzK
  have hinv := abs_sub_le_sq_mul_abs_erealCompression_sub hM
    ((hl₁ z hzK).2.trans (le_max_right _ _)) (hz_abs_l.trans (le_max_left _ _))
  rw [coe_toReal_of_mem_erealFiniteDomain (hKΩ hzK),
    coe_toReal_of_mem_erealFiniteDomain hz_fin_l] at hinv
  have hδz : |erealCompression (uLim z) - erealCompression (u l z)| < δ := by
    simpa [Real.dist_eq] using hl_δ z hzK
  have hstrict : (1 + M) ^ 2 * |erealCompression (uLim z) - erealCompression (u l z)| <
      ((1 + M) ^ 2 + 1) * δ :=
    (by nlinarith [abs_nonneg (erealCompression (uLim z) - erealCompression (u l z))] :
      (1 + M) ^ 2 * |erealCompression (uLim z) - erealCompression (u l z)| ≤
        ((1 + M) ^ 2 + 1) * |erealCompression (uLim z) - erealCompression (u l z)|).trans_lt
      (mul_lt_mul_of_pos_left hδz hden)
  rw [Real.dist_eq]; linarith [mul_div_cancel₀ ε hden.ne']

/-- On a locally compact space $Z$, uniform convergence of `erealCompression` on compacta to a
continuous $u_{\mathrm{lim}}$ implies locally uniform convergence of `EReal.toReal` on
`erealFiniteDomain`. -/
theorem tendstoLocallyUniformlyOn_toReal_erealFiniteDomain
    {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    {u : ℕ → Z → EReal} {uLim : Z → EReal} (huLim : Continuous uLim)
    (hunif : ∀ K : Set Z, IsCompact K →
      TendstoUniformlyOn (fun l z ↦ erealCompression (u l z))
        (fun z ↦ erealCompression (uLim z)) atTop K) :
    TendstoLocallyUniformlyOn (fun l z ↦ (u l z).toReal) (fun z ↦ (uLim z).toReal) atTop
      (erealFiniteDomain uLim) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_erealFiniteDomain huLim)]
  exact fun K hKΩ hKc ↦ tendstoUniformlyOn_toReal_of_erealCompression_tendstoUniformlyOn hKc hKΩ
    huLim.continuousOn (hunif K hKc)

/-- Non-vacuity witness for `erealFiniteDomain`: there exists $u : \mathbb{R} \to \mathrm{EReal}$
attaining both finite and infinite values, so `erealFiniteDomain` is both nonempty and proper. -/
theorem exists_mem_and_notMem_erealFiniteDomain_real :
    ∃ (u : ℝ → EReal) (x y : ℝ), x ∈ erealFiniteDomain u ∧ y ∉ erealFiniteDomain u := by
  classical
  refine ⟨fun z ↦ if z = 0 then ((1 : ℝ) : EReal) else ⊤, 0, 1, ?_, ?_⟩
  · simpa using ⟨EReal.coe_ne_bot 1, EReal.coe_ne_top 1⟩
  · simp

end FinitenessDomain

section EuclideanSnoc

/-- Canonical linear isometry equivalence identifying `WithLp` of `EuclideanSpace` and $\mathbb{R}$
with `EuclideanSpace` via `Fin.snoc`. -/
@[expose] noncomputable def EuclideanSpace.snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2)
  map_add' p q := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' r p := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  invFun q := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init q.ofLp), q.ofLp (Fin.last n))
  left_inv p := by apply WithLp.ofLp_injective 2; ext i <;> simp [Fin.init]
  right_inv q := by simp [Fin.snoc_init_self]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]; simp

/-- Definitional unfolding of `EuclideanSpace.snocLinearIsometryEquiv`. -/
lemma EuclideanSpace.snocLinearIsometryEquiv_def (n : ℕ) :
    ⇑(EuclideanSpace.snocLinearIsometryEquiv n) =
      fun p ↦ WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2) := rfl

/-- Forward evaluation of `EuclideanSpace.snocLinearIsometryEquiv`. -/
@[simp, grind =] lemma EuclideanSpace.snocLinearIsometryEquiv_apply (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    EuclideanSpace.snocLinearIsometryEquiv n p =
      WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2) := rfl

/-- Inverse evaluation of `EuclideanSpace.snocLinearIsometryEquiv`. -/
@[simp, grind =] lemma EuclideanSpace.snocLinearIsometryEquiv_symm_apply (n : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace.snocLinearIsometryEquiv n).symm q =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init q.ofLp), q.ofLp (Fin.last n)) := rfl

/-- Canonical homeomorphism between `EuclideanSpace` $\times \mathbb{R}$ and
`EuclideanSpace` induced by `Fin.snoc`. -/
@[expose] noncomputable def EuclideanSpace.snocHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
  invFun q := (WithLp.toLp 2 (Fin.init q.ofLp), q.ofLp (Fin.last n))
  left_inv p := by ext i <;> simp [Fin.init]
  right_inv q := by simp [Fin.snoc_init_self]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Fin.lastCases (by simpa using continuous_snd)
      (fun j ↦ by
        simpa using continuous_pi_iff.mp ((PiLp.continuous_ofLp 2 _).comp continuous_fst) j) i
  continuous_invFun := Continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      continuous_pi_iff.mp (PiLp.continuous_ofLp 2 _) j.castSucc)
    (continuous_pi_iff.mp (PiLp.continuous_ofLp 2 _) (Fin.last n))

/-- Definitional unfolding of `EuclideanSpace.snocHomeomorph`. -/
lemma EuclideanSpace.snocHomeomorph_def (n : ℕ) :
    ⇑(EuclideanSpace.snocHomeomorph n) =
      fun p ↦ WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2) := rfl

/-- Forward evaluation of `EuclideanSpace.snocHomeomorph`. -/
@[simp, grind =] lemma EuclideanSpace.snocHomeomorph_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace.snocHomeomorph n p = WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2) := rfl

/-- Inverse evaluation of `EuclideanSpace.snocHomeomorph`. -/
@[simp, grind =] lemma EuclideanSpace.snocHomeomorph_symm_apply (n : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace.snocHomeomorph n).symm q =
      (WithLp.toLp 2 (Fin.init q.ofLp), q.ofLp (Fin.last n)) := rfl

/-- Compatibility of `EuclideanSpace.snocHomeomorph` with `EuclideanSpace.snocLinearIsometryEquiv`
on `WithLp`. -/
theorem snocHomeomorph_eq_snocLinearIsometryEquiv (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace.snocHomeomorph n p =
      EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 p) := by
  rw [EuclideanSpace.snocHomeomorph_apply, EuclideanSpace.snocLinearIsometryEquiv_apply]

/-- Compatibility of the inverse of `EuclideanSpace.snocHomeomorph` with the inverse of
`EuclideanSpace.snocLinearIsometryEquiv`. -/
theorem snocHomeomorph_symm_eq_snocLinearIsometryEquiv_symm (n : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace.snocHomeomorph n).symm q =
      ((EuclideanSpace.snocLinearIsometryEquiv n).symm q).ofLp := by
  rw [EuclideanSpace.snocHomeomorph_symm_apply, EuclideanSpace.snocLinearIsometryEquiv_symm_apply]

end EuclideanSnoc
