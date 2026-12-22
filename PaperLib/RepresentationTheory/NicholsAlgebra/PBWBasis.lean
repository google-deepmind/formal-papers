module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem
public import PaperLib.Algebra.QuantumGroup.BraidedLieAlgebra
public import PaperLib.Meta.Megatheorem

/-!
# Kharchenko–Heckenberger PBW Bases of Diagonal Nichols Algebras

For a diagonal braiding matrix `q : Matrix I I Kˣ` over a field `K` of characteristic zero on a
finite index type `I`, Kharchenko's quantum PBW theorem and Heckenberger–Angiono's root-system
refinement provide a canonical ordered PBW basis of `NicholsAlgebra (valMatrix q)` indexed by
multi-homogeneous braided Lie generators `(gen j)_{j : J}` with truncation heights
`height j ∈ ℕ∞`.

## Main declarations

* `PaperLib.NicholsAlgebra.natToIntFinsupp`: canonical embedding `(I →₀ ℕ) → (I →₀ ℤ)` with
  `@[simp]` API lemmas (`natToIntFinsupp_zero`, `natToIntFinsupp_single`, `natToIntFinsupp_add`).
* `PaperLib.NicholsAlgebra.pbwMonomial`: ordered PBW monomial
  `∏_{j ∈ e.support} (gen j) ^ (e j)` in ascending order of `J` with `@[simp]` API lemmas
  (`pbwMonomial_zero`, `pbwMonomial_single`).
* `PaperLib.NicholsAlgebra.bichar_reflectVecWord`: bicharacter invariance along Weyl-groupoid
  reflection words (proved under standard Lean axioms).
* `PaperLib.NicholsAlgebra.kharchenko_heckenberger_pbw_basis` (`megatheorem`): existence of a
  Kharchenko–Heckenberger PBW basis of `NicholsAlgebra (valMatrix q)` in characteristic zero on
  canonical Mathlib/PaperLib carriers.
* `PaperLib.NicholsAlgebra.finite_nicholsAlgebra_of_isArithmetic_pbw`: PBW proof of the
  Heckenberger–Angiono finiteness theorem for arithmetic braidings with finite-order reflected
  diagonals.
* `PaperLib.NicholsAlgebra.finite_nicholsAlgebra_of_finite_nicholsBraidedLie_pbw`: PBW proof of
  the Wu–Zhang–Zhang finiteness theorem from finite-dimensional Nichols braided Lie algebras.
* `PaperLib.NicholsAlgebra.rankOne_kharchenko_heckenberger_pbw_basis`,
  `PaperLib.NicholsAlgebra.rankOne_trivial_sharpness`: unconditional rank-one base case and
  diagonal-sharpness witness under standard Lean axioms.

## References

* V. K. Kharchenko, *A quantum analog of the Poincaré–Birkhoff–Witt theorem*, Algebra and Logic
  **38** (1999), no. 4, 259–278, Theorem 2. DOI: `10.1007/bf02671731`.
* I. Heckenberger, *The Weyl groupoid of a Nichols algebra of diagonal type*, Invent. Math.
  **164** (2006), no. 1, 175–188, Theorem 2. DOI: `10.1007/s00222-005-0474-8`.
* I. Angiono, *On Nichols algebras of diagonal type*, J. Reine Angew. Math. **683** (2013),
  189–251, Theorem 4.13. DOI: `10.1515/crelle-2011-0008`.
* W. Wu, S. Zhang, Y.-Z. Zhang, *On Nichols (braided) Lie algebras*, Int. J. Math. **26**
  (2015), no. 10, 1550082, Theorem 4.3. DOI: `10.1142/s0129167x15500822`.
* I. Heckenberger, H.-J. Schneider, *Hopf Algebras and Root Systems*, Math. Surveys Monogr.
  **247**, Amer. Math. Soc., Providence, RI, 2020, Theorems 2.2.1, 13.3.1, and 13.5.3.
  DOI: `10.1090/surv/247`.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open NicholsAlgebra

namespace PaperLib.NicholsAlgebra

universe u v

/-! ### 1. Ordered PBW Monomials and Multi-Degree Coercion -/

/-- Canonical embedding `(I →₀ ℕ) → (I →₀ ℤ)` coercing each multiplicity to `ℤ`. -/
noncomputable def natToIntFinsupp {I : Type*} (d : I →₀ ℕ) : I →₀ ℤ :=
  d.mapRange (Nat.cast : ℕ → ℤ) rfl

/-- `natToIntFinsupp` sends `0` to `0`. -/
@[simp] theorem natToIntFinsupp_zero {I : Type*} : natToIntFinsupp (0 : I →₀ ℕ) = 0 := by
  simp [natToIntFinsupp]

/-- `natToIntFinsupp` sends a singleton `Finsupp.single i n` to `Finsupp.single i (n : ℤ)`. -/
@[simp] theorem natToIntFinsupp_single {I : Type*} (i : I) (n : ℕ) :
    natToIntFinsupp (Finsupp.single i n) = Finsupp.single i (n : ℤ) := by
  simp [natToIntFinsupp]

/-- `natToIntFinsupp` is additive. -/
@[simp] theorem natToIntFinsupp_add {I : Type*} (d₁ d₂ : I →₀ ℕ) :
    natToIntFinsupp (d₁ + d₂) = natToIntFinsupp d₁ + natToIntFinsupp d₂ := by
  ext i; simp [natToIntFinsupp]

/-- Ordered PBW monomial `∏_{j ∈ e.support} (gen j) ^ (e j)` in ascending order of `J`. -/
noncomputable def pbwMonomial {I J K : Type*} [CommRing K] [LinearOrder J]
    {q : Matrix I I K} (gen : J → NicholsAlgebra q) (e : J →₀ ℕ) :
    NicholsAlgebra q :=
  ((e.support.sort (· ≤ ·)).map fun j ↦ gen j ^ e j).prod

/-- The ordered PBW monomial of exponent `0` is `1`. -/
@[simp] theorem pbwMonomial_zero {I J K : Type*} [CommRing K] [LinearOrder J]
    {q : Matrix I I K} (gen : J → NicholsAlgebra q) :
    pbwMonomial gen (0 : J →₀ ℕ) = 1 := by
  simp [pbwMonomial]

/-- The ordered PBW monomial of a singleton exponent `Finsupp.single j m` is `gen j ^ m`. -/
@[simp] theorem pbwMonomial_single {I J K : Type*} [CommRing K] [LinearOrder J]
    {q : Matrix I I K} (gen : J → NicholsAlgebra q) (j : J) (m : ℕ) :
    pbwMonomial gen (Finsupp.single j m) = gen j ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [pbwMonomial]
  · simp [pbwMonomial, Finsupp.support_single j hm]

/-! ### 2. Bicharacter Invariance Along Weyl-Groupoid Reflections -/

private noncomputable def zBichar {I G : Type*} [CommGroup G] (q : Matrix I I G)
    (u v : I →₀ ℤ) : G :=
  u.prod fun a x ↦ (v.prod fun b y ↦ q a b ^ y) ^ x

private lemma zBichar_zero_left {I G : Type*} [CommGroup G] (q : Matrix I I G) (v : I →₀ ℤ) :
    zBichar q 0 v = 1 := by
  simp [zBichar]

private lemma zBichar_zero_right {I G : Type*} [CommGroup G] (q : Matrix I I G) (u : I →₀ ℤ) :
    zBichar q u 0 = 1 := by
  simp [zBichar, Finsupp.prod]

private lemma zBichar_single_left {I G : Type*} [CommGroup G] (q : Matrix I I G) (a : I) (x : ℤ)
    (v : I →₀ ℤ) :
    zBichar q (Finsupp.single a x) v = (v.prod fun b y ↦ q a b ^ y) ^ x := by
  unfold zBichar
  exact Finsupp.prod_single_index (zpow_zero _)

private lemma zBichar_single_single {I G : Type*} [CommGroup G] (q : Matrix I I G) (a b : I) :
    zBichar q (Finsupp.single a 1) (Finsupp.single b 1) = q a b := by
  rw [zBichar_single_left, Finsupp.prod_single_index (zpow_zero _), zpow_one, zpow_one]

private lemma zBichar_add_left {I G : Type*} [CommGroup G] (q : Matrix I I G)
    (u₁ u₂ v : I →₀ ℤ) :
    zBichar q (u₁ + u₂) v = zBichar q u₁ v * zBichar q u₂ v := by
  unfold zBichar
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

private lemma zBichar_add_right {I G : Type*} [CommGroup G] (q : Matrix I I G)
    (u v₁ v₂ : I →₀ ℤ) :
    zBichar q u (v₁ + v₂) = zBichar q u v₁ * zBichar q u v₂ := by
  simp only [zBichar]
  rw [← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun a _ ↦ ?_
  have h : (v₁ + v₂).prod (fun b y ↦ q a b ^ y) =
      (v₁.prod fun b y ↦ q a b ^ y) * (v₂.prod fun b y ↦ q a b ^ y) :=
    Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)
  rw [h, mul_zpow]

private lemma zBichar_neg_left {I G : Type*} [CommGroup G] (q : Matrix I I G) (u v : I →₀ ℤ) :
    zBichar q (-u) v = (zBichar q u v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← zBichar_add_left, neg_add_cancel, zBichar_zero_left]

private lemma zBichar_neg_right {I G : Type*} [CommGroup G] (q : Matrix I I G) (u v : I →₀ ℤ) :
    zBichar q u (-v) = (zBichar q u v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← zBichar_add_right, neg_add_cancel, zBichar_zero_right]

private lemma zBichar_sub_left {I G : Type*} [CommGroup G] (q : Matrix I I G)
    (u₁ u₂ v : I →₀ ℤ) :
    zBichar q (u₁ - u₂) v = zBichar q u₁ v * (zBichar q u₂ v)⁻¹ := by
  rw [sub_eq_add_neg, zBichar_add_left, zBichar_neg_left]

private lemma zBichar_sub_right {I G : Type*} [CommGroup G] (q : Matrix I I G)
    (u v₁ v₂ : I →₀ ℤ) :
    zBichar q u (v₁ - v₂) = zBichar q u v₁ * (zBichar q u v₂)⁻¹ := by
  rw [sub_eq_add_neg, zBichar_add_right, zBichar_neg_right]

private lemma zBichar_smul_left {I G : Type*} [CommGroup G] (q : Matrix I I G) (t : ℤ)
    (u v : I →₀ ℤ) :
    zBichar q (t • u) v = zBichar q u v ^ t := by
  induction t using Int.induction_on with
  | zero => simp [zBichar_zero_left]
  | succ n ih =>
    rw [add_smul, one_smul, zBichar_add_left, ih, zpow_add, zpow_one]
  | pred n ih =>
    rw [sub_smul, one_smul, zBichar_sub_left, ih, zpow_sub, zpow_one]

private lemma zBichar_smul_right {I G : Type*} [CommGroup G] (q : Matrix I I G) (t : ℤ)
    (u v : I →₀ ℤ) :
    zBichar q u (t • v) = zBichar q u v ^ t := by
  induction t using Int.induction_on with
  | zero => simp [zBichar_zero_right]
  | succ n ih =>
    rw [add_smul, one_smul, zBichar_add_right, ih, zpow_add, zpow_one]
  | pred n ih =>
    rw [sub_smul, one_smul, zBichar_sub_right, ih, zpow_sub, zpow_one]

private lemma zBichar_reflectBraiding {I G : Type*} [CommGroup G] (k : I) (c : I → ℤ)
    (q : Matrix I I G) (u v : I →₀ ℤ) :
    zBichar q (reflectVec k c u) (reflectVec k c v) = zBichar (reflectBraiding k c q) u v := by
  have hbasis : ∀ a b : I,
      zBichar q (reflectVec k c (Finsupp.single a 1)) (reflectVec k c (Finsupp.single b 1)) =
        reflectBraiding k c q a b := by
    intro a b
    rw [reflectVec_single, reflectVec_single, one_mul, one_mul,
      zBichar_sub_left, zBichar_sub_right, zBichar_sub_right,
      zBichar_smul_left, zBichar_smul_right, zBichar_smul_left, zBichar_smul_right,
      zBichar_single_single, zBichar_single_single, zBichar_single_single, zBichar_single_single,
      reflectBraiding_apply]
    simp only [mul_inv, ← zpow_neg, ← zpow_mul, neg_neg, mul_comm (c b) (c a)]
    ac_rfl
  induction u using Finsupp.induction with
  | zero => simp [zBichar_zero_left]
  | single_add a x u _ _ ihu =>
    rw [reflectVec_add, zBichar_add_left, zBichar_add_left, ihu]
    congr 1
    clear ihu
    have hx : Finsupp.single a x = x • Finsupp.single a 1 := by
      ext j; simp
    rw [hx, reflectVec_smul, zBichar_smul_left, zBichar_smul_left]
    congr 1
    induction v using Finsupp.induction with
    | zero => simp [zBichar_zero_right]
    | single_add b y v _ _ ihv =>
      rw [reflectVec_add, zBichar_add_right, zBichar_add_right, ihv]
      congr 1
      have hy : Finsupp.single b y = y • Finsupp.single b 1 := by
        ext j; simp
      rw [hy, reflectVec_smul, zBichar_smul_right, zBichar_smul_right, hbasis,
        zBichar_single_single]

private lemma zBichar_reflectVecWord {I K : Type*} [Field K] (q : Matrix I I Kˣ)
    (w : List I) (u v : I →₀ ℤ) :
    zBichar q (reflectVecWord q w u) (reflectVecWord q w v) =
      zBichar (reflMatrixWord q w) u v := by
  induction w generalizing q with
  | nil => rfl
  | cons k w ih =>
    simp only [reflectVecWord_cons, reflMatrixWord_cons]
    rw [zBichar_reflectBraiding]
    exact ih (reflMatrix q k)

private lemma bichar_valMatrix_eq_zBichar {I K : Type*} [Field K] (q : Matrix I I Kˣ)
    (d₁ d₂ : I →₀ ℕ) :
    bichar (valMatrix q) d₁ d₂ =
      Units.val (zBichar q (natToIntFinsupp d₁) (natToIntFinsupp d₂)) := by
  induction d₁ using Finsupp.induction with
  | zero => simp [natToIntFinsupp_zero, zBichar_zero_left]
  | single_add a m d₁ _ _ ih1 =>
    rw [bichar_add_left, natToIntFinsupp_add, zBichar_add_left, Units.val_mul, ih1]
    congr 1
    clear ih1
    have hm : Finsupp.single a m = m • Finsupp.single a 1 := by
      ext j; simp
    have hmz : Finsupp.single a (m : ℤ) = (m : ℤ) • Finsupp.single a 1 := by
      ext j; simp
    rw [hm, bichar_smul_left, ← hm, natToIntFinsupp_single, hmz, zBichar_smul_left,
      Units.val_zpow_eq_zpow_val, zpow_natCast]
    congr 1
    induction d₂ using Finsupp.induction with
    | zero => simp [natToIntFinsupp_zero, zBichar_zero_right]
    | single_add b n d₂ _ _ ih2 =>
      rw [bichar_add_right, natToIntFinsupp_add, zBichar_add_right, Units.val_mul, ih2]
      congr 1
      have hn : Finsupp.single b n = n • Finsupp.single b 1 := by
        ext j; simp
      have hnz : Finsupp.single b (n : ℤ) = (n : ℤ) • Finsupp.single b 1 := by
        ext j; simp
      rw [hn, bichar_smul_right, bichar_single_single, ← hn, natToIntFinsupp_single, hnz,
        zBichar_smul_right, zBichar_single_single, Units.val_zpow_eq_zpow_val, zpow_natCast,
        valMatrix_apply]

/-- Along any Weyl-groupoid reflection word `w : List I`, the self-braiding `χ_q(d, d)` of a
multi-degree `d : I →₀ ℕ` representing `±s_w(e_i)` equals the reflected diagonal entry
`reflMatrixWord q w i i`. -/
theorem bichar_reflectVecWord {I K : Type*} [Field K] (q : Matrix I I Kˣ)
    (w : List I) (i : I) (d : I →₀ ℕ)
    (hd : natToIntFinsupp d = reflectVecWord q w (Finsupp.single i 1) ∨
      natToIntFinsupp d = -reflectVecWord q w (Finsupp.single i 1)) :
    bichar (valMatrix q) d d = (reflMatrixWord q w i i : K) := by
  rw [bichar_valMatrix_eq_zBichar]
  rcases hd with h | h
  · rw [h, zBichar_reflectVecWord, zBichar_single_single]
  · rw [h, zBichar_neg_left, zBichar_neg_right, inv_inv, zBichar_reflectVecWord,
      zBichar_single_single]

/-! ### 3. Kharchenko–Heckenberger PBW Basis Megatheorem -/

/-- **Kharchenko–Heckenberger PBW Basis Theorem** (V. K. Kharchenko, *Algebra and Logic* **38**,
1999, no. 4, 259–278, Theorem 2, DOI: `10.1007/bf02671731`; I. Heckenberger, *Invent. Math.*
**164**, 2006, no. 1, 175–188, Theorem 2, DOI: `10.1007/s00222-005-0474-8`; I. Angiono, *J. Reine
Angew. Math.* **683**, 2013, 189–251, Theorem 4.13, DOI: `10.1515/crelle-2011-0008`;
I. Heckenberger and H.-J. Schneider, *Hopf Algebras and Root Systems*, Math. Surveys Monogr.
**247**, AMS, 2020, Theorems 2.2.1, 13.3.1, and 13.5.3, DOI: `10.1090/surv/247`):
over a field `K` of characteristic zero and a finite index type `I`, every diagonal Nichols algebra
`NicholsAlgebra (valMatrix q)` admits a linearly ordered set `J` of multi-homogeneous braided Lie
generators with heights `≥ 2` whose height-bounded ordered monomials form a `K`-basis, with
`Finite J ↔ IsArithmeticBraiding q` whenever all `q i i ≠ 1`, and in the arithmetic regime with
degrees in `weylRealRoots q` and heights equal to `quantumTruncOrder`. -/
megatheorem kharchenko_heckenberger_pbw_basis
    {I : Type u} {K : Type v} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ) :
    ∃ (J : Type u) (linOrd : LinearOrder J) (deg : J → (I →₀ ℕ))
      (gen : J → NicholsAlgebra (valMatrix q)) (height : J → ℕ∞)
      (pbwBasis : Module.Basis { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } K
        (NicholsAlgebra (valMatrix q))),
      (∀ j, (2 : ℕ∞) ≤ height j ∧ gen j ∈ nicholsBraidedLieAlgebra (valMatrix q) ∧
        gen j ∈ nicholsMultiDegSubmodule (valMatrix q) (deg j)) ∧
      (∀ e, pbwBasis e = @pbwMonomial _ _ _ _ linOrd _ gen e.val) ∧
      ((∀ i : I, q i i ≠ 1) → (Finite J ↔ IsArithmeticBraiding q)) ∧
      (IsArithmeticBraiding q → ∀ j, natToIntFinsupp (deg j) ∈ weylRealRoots q ∧
        height j = quantumTruncOrder (bichar (valMatrix q) (deg j) (deg j)))

/-! ### 4. Finiteness Corollaries from the PBW Basis Theorem -/

private lemma finite_pbwExponents {J : Type*} [Finite J] {height : J → ℕ∞}
    (hfin : ∀ j : J, height j ≠ ⊤) :
    Finite { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } := by
  have hex : ∀ j : J, ∃ n : ℕ, height j = (n : ℕ∞) := fun j ↦
    let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin j); ⟨n, hn.symm⟩
  choose bound hbound using hex
  let φ : { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } → (j : J) → Fin (bound j) :=
    fun e j ↦ ⟨e.val j, Nat.cast_lt.mp (by rw [← hbound j]; exact e.property j)⟩
  have hφ : Function.Injective φ := fun e₁ e₂ h ↦ Subtype.ext <| Finsupp.ext fun j ↦ by
    have := congrArg Fin.val (congrFun h j)
    exact this
  exact Finite.of_injective φ hφ

/-- **Heckenberger–Angiono PBW finiteness theorem**, derived from
`kharchenko_heckenberger_pbw_basis`: in characteristic zero, an arithmetic diagonal braiding `q`
whose reflected diagonal entries all have finite multiplicative order has finite-dimensional
`NicholsAlgebra (valMatrix q)`. -/
@[megatheorem_corollary]
theorem finite_nicholsAlgebra_of_isArithmetic_pbw
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hq : IsArithmeticBraiding q)
    (hord : ∀ (w : List I) (i : I), IsOfFinOrder (reflMatrixWord q w i i)) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  obtain ⟨J, linOrd, deg, gen, height, pbwBasis, _, _, hfinIff, harith⟩ :=
    kharchenko_heckenberger_pbw_basis q
  have hdiagAll : ∀ (w : List I) (i : I), reflMatrixWord q w i i ≠ 1 :=
    (isArithmeticBraiding_iff.mp hq).2.1
  have hdiag : ∀ i : I, q i i ≠ 1 := fun i ↦ hdiagAll [] i
  have hfinJ : Finite J := (hfinIff hdiag).mpr hq
  have hht : ∀ j : J, height j ≠ ⊤ := by
    intro j
    rw [(harith hq j).2]
    obtain ⟨w, i, hwi⟩ := mem_weylRealRoots_iff.mp (harith hq j).1
    rw [bichar_reflectVecWord q w i (deg j) (Or.inl hwi),
      quantumTruncOrder_units_eq_orderOf_of_isOfFinOrder (hdiagAll w i) (hord w i)]
    exact ENat.natCast_ne_top _
  let _ : Finite { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } :=
    @finite_pbwExponents J hfinJ height hht
  exact Module.Finite.of_basis pbwBasis

private lemma pow_mem_nicholsMultiDegSubmodule {I K : Type*} [CommRing K] (Q : Matrix I I K)
    {d : I →₀ ℕ} {x : NicholsAlgebra Q} (hx : x ∈ nicholsMultiDegSubmodule Q d) (m : ℕ) :
    x ^ m ∈ nicholsMultiDegSubmodule Q (m • d) := by
  induction m with
  | zero =>
    simp only [pow_zero, zero_smul]
    exact one_mem_nicholsMultiDegSubmodule_zero Q
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact nicholsMultiDegSubmodule_mul Q ih hx

private lemma pow_mem_nicholsBraidedLieAlgebra_of_height_top {I K : Type*} [Field K]
    (Q : Matrix I I K) {d : I →₀ ℕ} {x : NicholsAlgebra Q}
    (hlie : x ∈ nicholsBraidedLieAlgebra Q)
    (hdeg : x ∈ nicholsMultiDegSubmodule Q d)
    (hne : ∀ m : ℕ, 1 ≤ m → (1 : K) - bichar Q d d ^ m ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → x ^ m ∈ nicholsBraidedLieAlgebra Q := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simpa using hlie
  | succ k ih =>
    have hprev : x ^ (k + 1) ∈ nicholsBraidedLieAlgebra Q := ih (by omega)
    have hbr : nicholsBraidedBracket Q x (x ^ (k + 1)) ∈ nicholsBraidedLieAlgebra Q :=
      nicholsBraidedBracket_mem_nicholsBraidedLieAlgebra Q hlie hprev
    have hcalc : nicholsBraidedBracket Q x (x ^ (k + 1)) =
        ((1 : K) - bichar Q d d ^ (k + 1)) • x ^ (k + 2) := by
      rw [nicholsBraidedBracket_of_mem_multiDeg Q hdeg
        (pow_mem_nicholsMultiDegSubmodule Q hdeg (k + 1)),
        bichar_smul_right, ← pow_succ', ← pow_succ, Algebra.smul_def, Algebra.smul_def,
        map_sub, map_one, sub_mul, one_mul]
    rw [hcalc] at hbr
    have hsmul := (nicholsBraidedLieAlgebra Q).smul_mem ((1 : K) - bichar Q d d ^ (k + 1))⁻¹ hbr
    rw [smul_smul, inv_mul_cancel₀ (hne (k + 1) (by omega)), one_smul] at hsmul
    exact hsmul

/-- **Wu–Zhang–Zhang braided Lie finiteness theorem**, derived from
`kharchenko_heckenberger_pbw_basis`: in characteristic zero, if `q i i ≠ 1` for all `i` and
`nicholsBraidedLieAlgebra (valMatrix q)` is finite-dimensional, then `NicholsAlgebra (valMatrix q)`
is finite-dimensional. -/
@[megatheorem_corollary]
theorem finite_nicholsAlgebra_of_finite_nicholsBraidedLie_pbw
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hdiag : ∀ i : I, q i i ≠ 1)
    (hfin : Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  obtain ⟨J, linOrd, deg, gen, height, pbwBasis, hgen, happly, hfinIff, harith⟩ :=
    kharchenko_heckenberger_pbw_basis q
  have hfinJ : Finite J := by
    let e₁ : J → { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } := fun j ↦
      ⟨Finsupp.single j 1, fun j' ↦ by
        by_cases h : j' = j
        · subst h
          rw [Finsupp.single_eq_same]
          exact lt_of_lt_of_le (by decide : ((1 : ℕ) : ℕ∞) < 2) (hgen j').1
        · rw [Finsupp.single_eq_of_ne h]
          exact lt_of_lt_of_le (by decide : ((0 : ℕ) : ℕ∞) < 2) (hgen j').1⟩
    have he₁ : Function.Injective e₁ := fun j₁ j₂ h ↦
      Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h)
    let f : J → nicholsBraidedLieAlgebra (valMatrix q) := fun j ↦ ⟨gen j, (hgen j).2.1⟩
    have hcomp : ((nicholsBraidedLieAlgebra (valMatrix q)).subtype ∘ f) = pbwBasis ∘ e₁ := by
      ext j
      change gen j = pbwBasis (e₁ j)
      rw [happly, @pbwMonomial_single _ _ _ _ linOrd, pow_one]
    have hli : LinearIndependent K f := by
      refine LinearIndependent.of_comp (nicholsBraidedLieAlgebra (valMatrix q)).subtype ?_
      rw [hcomp]
      exact pbwBasis.linearIndependent.comp e₁ he₁
    by_contra hinf
    let _ : Infinite J := not_finite_iff_infinite.mp hinf
    exact Module.Finite.not_linearIndependent_of_infinite f hli
  have hq : IsArithmeticBraiding q := (hfinIff hdiag).mp hfinJ
  have hdiagAll : ∀ (w : List I) (i : I), reflMatrixWord q w i i ≠ 1 :=
    (isArithmeticBraiding_iff.mp hq).2.1
  have hht : ∀ j : J, height j ≠ ⊤ := by
    intro j htop
    have hqtop : quantumTruncOrder (bichar (valMatrix q) (deg j) (deg j)) = ⊤ := by
      rw [← (harith hq j).2, htop]
    obtain ⟨w, i, hwi⟩ := mem_weylRealRoots_iff.mp (harith hq j).1
    have hlam : bichar (valMatrix q) (deg j) (deg j) = (reflMatrixWord q w i i : K) :=
      bichar_reflectVecWord q w i (deg j) (Or.inl hwi)
    have hlam1 : bichar (valMatrix q) (deg j) (deg j) ≠ 1 := by
      rw [hlam]
      intro h1
      exact hdiagAll w i (Units.ext h1)
    have hne : ∀ m : ℕ, 1 ≤ m → (1 : K) - bichar (valMatrix q) (deg j) (deg j) ^ m ≠ 0 := by
      intro m hm h0
      have hpow : bichar (valMatrix q) (deg j) (deg j) ^ m = 1 := (sub_eq_zero.mp h0).symm
      by_cases hm1 : m = 1
      · subst hm1; rw [pow_one] at hpow; exact hlam1 hpow
      · exact quantumTruncOrder_eq_top_iff.mp hqtop m (by omega)
          ((qInt_eq_zero_iff_pow_eq_one hlam1).mpr hpow)
    have hpow_mem : ∀ m : ℕ, gen j ^ (m + 1) ∈ nicholsBraidedLieAlgebra (valMatrix q) :=
      fun m ↦ pow_mem_nicholsBraidedLieAlgebra_of_height_top (valMatrix q)
        (hgen j).2.1 (hgen j).2.2 hne (m + 1) (Nat.succ_pos m)
    let ep : ℕ → { e : J →₀ ℕ // ∀ j', (e j' : ℕ∞) < height j' } := fun m ↦
      ⟨Finsupp.single j (m + 1), fun j' ↦ by
        by_cases h : j' = j
        · subst h; rw [htop]; exact ENat.natCast_lt_top _
        · rw [Finsupp.single_eq_of_ne h]
          exact lt_of_lt_of_le (by decide : ((0 : ℕ) : ℕ∞) < 2) (hgen j').1⟩
    have hep : Function.Injective ep := fun m₁ m₂ h ↦ by
      have hval := congrArg (fun x ↦ x.val j) h
      simp only [ep, Finsupp.single_eq_same] at hval
      omega
    let g : ℕ → nicholsBraidedLieAlgebra (valMatrix q) := fun m ↦ ⟨gen j ^ (m + 1), hpow_mem m⟩
    have hcomp : ((nicholsBraidedLieAlgebra (valMatrix q)).subtype ∘ g) = pbwBasis ∘ ep := by
      ext m
      change gen j ^ (m + 1) = pbwBasis (ep m)
      rw [happly, @pbwMonomial_single _ _ _ _ linOrd]
    have hli : LinearIndependent K g := by
      refine LinearIndependent.of_comp (nicholsBraidedLieAlgebra (valMatrix q)).subtype ?_
      rw [hcomp]
      exact pbwBasis.linearIndependent.comp ep hep
    exact Module.Finite.not_linearIndependent_of_infinite g hli
  let _ : Finite { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } :=
    @finite_pbwExponents J hfinJ height hht
  exact Module.Finite.of_basis pbwBasis

/-! ### 5. Unconditional Rank-One Base Case and Sharpness Witness -/

/-- Unconditional rank-one base case under standard Lean axioms: every `1 × 1` diagonal braiding
`q : Matrix (Fin 1) (Fin 1) Kˣ` over any field `K` satisfies the exact conclusion of
`kharchenko_heckenberger_pbw_basis`, with `J = Unit`, `gen () = ι (valMatrix q) 0`, and
`height () = quantumTruncOrder (q 0 0 : K)`. -/
theorem rankOne_kharchenko_heckenberger_pbw_basis {K : Type*} [Field K]
    (q : Matrix (Fin 1) (Fin 1) Kˣ) :
    ∃ (J : Type) (linOrd : LinearOrder J) (deg : J → (Fin 1 →₀ ℕ))
      (gen : J → NicholsAlgebra (valMatrix q)) (height : J → ℕ∞)
      (pbwBasis : Module.Basis { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } K
        (NicholsAlgebra (valMatrix q))),
      (∀ j, (2 : ℕ∞) ≤ height j ∧ gen j ∈ nicholsBraidedLieAlgebra (valMatrix q) ∧
        gen j ∈ nicholsMultiDegSubmodule (valMatrix q) (deg j)) ∧
      (∀ e, pbwBasis e = @pbwMonomial _ _ _ _ linOrd _ gen e.val) ∧
      ((∀ i : Fin 1, q i i ≠ 1) → (Finite J ↔ IsArithmeticBraiding q)) ∧
      (IsArithmeticBraiding q → ∀ j, natToIntFinsupp (deg j) ∈ weylRealRoots q ∧
        height j = quantumTruncOrder (bichar (valMatrix q) (deg j) (deg j))) := by
  let h : Unit → ℕ∞ := fun _ ↦ quantumTruncOrder (q 0 0 : K)
  let b : Module.Basis { e : Unit →₀ ℕ // ∀ u, (e u : ℕ∞) < h u } K
      (NicholsAlgebra (valMatrix q)) :=
    if htop : quantumTruncOrder (q 0 0 : K) = ⊤ then
      (rankOnePolyBasis (q := valMatrix q) htop).reindex
        { toFun := fun m ↦ ⟨Finsupp.single () m, fun _ ↦ by
            change (Finsupp.single () m () : ℕ∞) < quantumTruncOrder (q 0 0 : K)
            rw [htop]; exact ENat.natCast_lt_top _⟩
          invFun := fun e ↦ e.val ()
          left_inv := fun m ↦ by simp
          right_inv := fun e ↦ Subtype.ext <| Finsupp.ext fun u ↦ by cases u; simp }
    else
      let N : ℕ := (ENat.ne_top_iff_exists.mp htop).choose
      have hN : quantumTruncOrder (q 0 0 : K) = (N : ℕ∞) :=
        (ENat.ne_top_iff_exists.mp htop).choose_spec.symm
      (rankOneTruncatedBasis (q := valMatrix q) hN).reindex
        { toFun := fun k ↦ ⟨Finsupp.single () k.val, fun _ ↦ by
            change (Finsupp.single () k.val () : ℕ∞) < quantumTruncOrder (q 0 0 : K)
            rw [Finsupp.single_eq_same, hN]
            exact Nat.cast_lt.mpr k.isLt⟩
          invFun := fun e ↦ ⟨e.val (), Nat.cast_lt.mp (by rw [← hN]; exact e.property ())⟩
          left_inv := fun k ↦ Fin.ext (by simp)
          right_inv := fun e ↦ Subtype.ext <| Finsupp.ext fun u ↦ by cases u; simp }
  refine ⟨Unit, inferInstance, fun _ ↦ Finsupp.single 0 1, fun _ ↦ ι (valMatrix q) 0, h, b,
    fun _ ↦ ⟨two_le_quantumTruncOrder _, ι_mem_nicholsBraidedLieAlgebra (valMatrix q) 0,
      ι_mem_nicholsMultiDegSubmodule (valMatrix q) 0⟩, ?_, ?_, ?_⟩
  · intro e
    have heq : e.val = Finsupp.single () (e.val ()) := Finsupp.ext fun u ↦ by cases u; simp
    have hmon : pbwMonomial (fun _ : Unit ↦ ι (valMatrix q) 0) e.val =
        ι (valMatrix q) 0 ^ e.val () := by
      conv_lhs => rw [heq]
      exact pbwMonomial_single _ () (e.val ())
    rw [hmon]
    dsimp only [b]
    split_ifs with htop
    · rw [Module.Basis.reindex_apply]
      exact rankOnePolyBasis_apply (q := valMatrix q) htop (e.val ())
    · rw [Module.Basis.reindex_apply]
      exact rankOneTruncatedBasis_apply (q := valMatrix q)
        (ENat.ne_top_iff_exists.mp htop).choose_spec.symm _
  · intro hdiag
    refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
    rw [← GeneralizedDynkinDiagram.isArithmetic_ofBraiding_iff,
      GeneralizedDynkinDiagram.isArithmetic_fin1_iff,
      GeneralizedDynkinDiagram.ofBraiding_vertexLabel]
    exact hdiag 0
  · intro _ _
    refine ⟨?_, ?_⟩
    · rw [natToIntFinsupp_single, Nat.cast_one]
      exact single_mem_weylRealRoots q 0
    · rw [bichar_single_single, valMatrix_apply]

/-- Unconditional sharpness witness under standard Lean axioms: for the trivial rank-one braiding
`q = !![1]` over `ℚ`, the PBW basis theorem holds and `nicholsBraidedLieAlgebra (valMatrix q)` is
finite-dimensional, yet `q` is not arithmetic and `NicholsAlgebra (valMatrix q)` is
infinite-dimensional, witnessing the sharpness of the hypothesis `q i i ≠ 1`. -/
theorem rankOne_trivial_sharpness :
    let q : Matrix (Fin 1) (Fin 1) ℚˣ := Matrix.of fun _ _ ↦ 1
    (∃ (J : Type) (linOrd : LinearOrder J) (deg : J → (Fin 1 →₀ ℕ))
        (gen : J → NicholsAlgebra (valMatrix q)) (height : J → ℕ∞)
        (pbwBasis : Module.Basis { e : J →₀ ℕ // ∀ j, (e j : ℕ∞) < height j } ℚ
          (NicholsAlgebra (valMatrix q))),
        (∀ j, (2 : ℕ∞) ≤ height j ∧ gen j ∈ nicholsBraidedLieAlgebra (valMatrix q) ∧
          gen j ∈ nicholsMultiDegSubmodule (valMatrix q) (deg j)) ∧
        (∀ e, pbwBasis e = @pbwMonomial _ _ _ _ linOrd _ gen e.val) ∧
        ((∀ i : Fin 1, q i i ≠ 1) → (Finite J ↔ IsArithmeticBraiding q)) ∧
        (IsArithmeticBraiding q → ∀ j, natToIntFinsupp (deg j) ∈ weylRealRoots q ∧
          height j = quantumTruncOrder (bichar (valMatrix q) (deg j) (deg j)))) ∧
      ¬ IsArithmeticBraiding q ∧
      Module.Finite ℚ (nicholsBraidedLieAlgebra (valMatrix q)) ∧
      ¬ Module.Finite ℚ (NicholsAlgebra (valMatrix q)) := by
  intro q
  have hwt := rankOneTrivial_nicholsBraidedLie_finite_and_nichols_infinite
  exact ⟨rankOne_kharchenko_heckenberger_pbw_basis q,
    not_isArithmeticBraiding_of_diag_eq_one (i := 0) rfl, hwt.2.1, hwt.2.2⟩

end PaperLib.NicholsAlgebra
