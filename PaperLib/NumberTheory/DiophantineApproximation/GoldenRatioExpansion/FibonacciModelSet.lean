module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The Dirichlet Ring, Fibonacci Cut-and-Project Model Sets, and Quasiaddition

This module develops the one-dimensional Fibonacci cut-and-project quasicrystal framework and
quasiaddition operation in the Dirichlet ring $\mathbb{Z}[\tau] = \mathbb{Z}[\frac{1+\sqrt{5}}{2}]$,
following Levine--Steinhardt (1986), Moody--Patera (1993), and Baake--Grimm (2017):

1. **Dirichlet ring and Galois star map**: `PaperLib.GoldenRatioExpansion.DirichletInt` realized
   as `QuadraticAlgebra ℤ 1 1` ($\tau^2 = \tau + 1$), canonical real embedding
   `PaperLib.GoldenRatioExpansion.dirichletToReal`, Galois star involution
   `PaperLib.GoldenRatioExpansion.dirichletStar` ($n_1 + n_2 \tau \mapsto n_1 + (1 - \tau) n_2$),
   density of star images in $\mathbb{R}$, and irrationality barriers.
2. **Cut-and-project model sets and explicit parametrization**:
   `PaperLib.GoldenRatioExpansion.fibModelSet Ω` ($\{n \in \mathbb{Z}[\tau] \mid n^* \in \Omega\}$),
   lattice-strip equivalence `PaperLib.GoldenRatioExpansion.mem_fibModelSet_Ioc_iff_strip`,
   characteristic indicator `PaperLib.GoldenRatioExpansion.fibChi`, explicit floor
   parametrization `PaperLib.GoldenRatioExpansion.fibExplicit α β m = ⌊m / τ + α⌋ + m τ + β`,
   bijection `PaperLib.GoldenRatioExpansion.fibExplicitEquiv` onto
   `PaperLib.GoldenRatioExpansion.fibModelSet (Set.Ioc (-1 + α + β) (α + β))`, and
   half-integer inversion symmetry `PaperLib.GoldenRatioExpansion.fibExplicit_half_zero_neg`.
3. **Quasiaddition and convex-window closure**:
   `PaperLib.GoldenRatioExpansion.dirichletQuasiAdd n m = τ ^ 2 * n - τ * m` and
   `PaperLib.GoldenRatioExpansion.realQuasiAdd x y = φ ^ 2 * x - φ * y`, algebraic identities
   (non-commutativity, non-associativity, flexibility, idempotency, left reflection, translation
   equivariance, symmetrized sum, skew difference), star-map convexity
   `PaperLib.GoldenRatioExpansion.dirichletStar_dirichletQuasiAdd`, closure of convex-window model
   sets `PaperLib.GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet`, closed-form index
   formula `PaperLib.GoldenRatioExpansion.dirichletQuasiAdd_fibExplicit`, and floor-addition
   congruences.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, DOI `10.1017/cbo9780511546563`.
* M. Baake and U. Grimm, *Aperiodic Order*, Encyclopedia of Mathematics and its Applications 149,
  Cambridge University Press, 2013, DOI `10.1017/cbo9781139025256`.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics 84, Springer-Verlag, New York, 1990,
  DOI `10.1007/978-1-4757-2103-4`.
* R. V. Moody, "Model Sets: A Survey", in *From Quasicrystals to More Complex Systems*,
  Springer-Verlag, Berlin, 2000, DOI `10.1007/978-3-662-04253-3_6`.
* R. V. Moody and J. Patera, "Quasicrystals and icosians", *Journal of Physics A: Mathematical
  and General* 26 (1993), DOI `10.1088/0305-4470/26/12/022`.
* Daniele Corradetti, David Chester, Raymond Aschheim, Klee Irwin, *Three Fibonacci-Chain
  Aperiodic Algebras*, arXiv:2302.04044 (2023) (source licensed under CC BY 4.0).
-/

namespace PaperLib.GoldenRatioExpansion

public section

section DirichletRing

/-- The Dirichlet ring $\mathbb{Z}[\tau] = \mathbb{Z} + \tau\mathbb{Z}$, realized as
`QuadraticAlgebra ℤ 1 1` where $\tau^2 = 1 + \tau$. -/
abbrev DirichletInt := QuadraticAlgebra ℤ 1 1

/-- The distinguished generator $\tau = \langle 0, 1 \rangle \in \mathbb{Z}[\tau]$. -/
@[expose] def dirichletTau : DirichletInt := QuadraticAlgebra.omega

/-- Definitional unfolding of `dirichletTau`. -/
theorem dirichletTau_def : dirichletTau = (QuadraticAlgebra.omega : DirichletInt) :=
  rfl

/-- Real part of `dirichletTau` is `0`. -/
@[simp, grind =]
theorem dirichletTau_re : dirichletTau.re = 0 :=
  rfl

/-- Imaginary part of `dirichletTau` is `1`. -/
@[simp, grind =]
theorem dirichletTau_im : dirichletTau.im = 1 :=
  rfl

/-- Defining quadratic identity `dirichletTau ^ 2 = dirichletTau + 1`. -/
theorem dirichletTau_sq : dirichletTau ^ 2 = dirichletTau + 1 := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Decomposition of any Dirichlet integer `n` in the integral basis `{1, dirichletTau}`. -/
theorem dirichletInt_eq_add_mul_dirichletTau (n : DirichletInt) :
    n = (n.re : DirichletInt) + (n.im : DirichletInt) * dirichletTau := by
  ext <;> simp

/-- Canonical ring embedding `DirichletInt →+* ℝ` sending `dirichletTau` to `Real.goldenRatio`. -/
@[expose] noncomputable def dirichletToReal : DirichletInt →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
    ⟨Real.goldenRatio, by
      rw [← sq, Real.goldenRatio_sq]
      simp [add_comm]⟩).toRingHom

/-- Definitional unfolding of `dirichletToReal`. -/
theorem dirichletToReal_def :
    dirichletToReal =
      (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
        ⟨Real.goldenRatio, by
          rw [← sq, Real.goldenRatio_sq]
          simp [add_comm]⟩).toRingHom :=
  rfl

/-- Evaluation formula `dirichletToReal n = n.re + n.im * Real.goldenRatio`. -/
@[simp, grind =]
theorem dirichletToReal_apply (n : DirichletInt) :
    dirichletToReal n = (n.re : ℝ) + (n.im : ℝ) * Real.goldenRatio := by
  simp [dirichletToReal_def, zsmul_eq_mul]

/-- The embedding `dirichletToReal` maps `dirichletTau` to `Real.goldenRatio`. -/
theorem dirichletToReal_dirichletTau :
    dirichletToReal dirichletTau = Real.goldenRatio := by
  simp

/-- The embedding `dirichletToReal : DirichletInt →+* ℝ` is injective. -/
theorem dirichletToReal_injective : Function.Injective dirichletToReal := by
  intro n m hnm
  simp only [dirichletToReal_apply] at hnm
  have him : n.im = m.im := by
    by_contra hne
    have hden : (n.im : ℝ) - m.im ≠ 0 :=
      sub_ne_zero.mpr (Int.cast_injective.ne hne)
    apply Real.goldenRatio_irrational
    refine ⟨((m.re - n.re : ℤ) : ℚ) / ((n.im - m.im : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hden]
    linarith
  have hre : n.re = m.re := by
    have hcast : (n.re : ℝ) = (m.re : ℝ) := by
      rw [him] at hnm
      linarith
    exact_mod_cast hcast
  exact QuadraticAlgebra.ext hre him

/-- The Galois conjugation star map `n₁ + n₂ τ ↦ n₁ + (1 - τ) n₂` on `DirichletInt`. -/
@[expose] def dirichletStar : DirichletInt ≃ₐ[ℤ] DirichletInt :=
  QuadraticAlgebra.starAlgEquiv

/-- Definitional unfolding of `dirichletStar`. -/
theorem dirichletStar_def : dirichletStar = QuadraticAlgebra.starAlgEquiv :=
  rfl

/-- Application of `dirichletStar` agrees with `Star.star` on `DirichletInt`. -/
theorem dirichletStar_apply (n : DirichletInt) : dirichletStar n = star n :=
  rfl

/-- Real part of `dirichletStar n` is `n.re + n.im`. -/
@[simp, grind =]
theorem dirichletStar_re (n : DirichletInt) : (dirichletStar n).re = n.re + n.im := by
  simp [dirichletStar_def]

/-- Imaginary part of `dirichletStar n` is `-n.im`. -/
@[simp, grind =]
theorem dirichletStar_im (n : DirichletInt) : (dirichletStar n).im = -n.im := by
  simp [dirichletStar_def]

/-- `dirichletStar` is an involution. -/
@[simp, grind =]
theorem dirichletStar_involutive (n : DirichletInt) : dirichletStar (dirichletStar n) = n := by
  ext <;> simp

/-- Action of `dirichletStar` on `dirichletTau`: `dirichletStar dirichletTau = 1 - dirichletTau`. -/
theorem dirichletStar_dirichletTau : dirichletStar dirichletTau = 1 - dirichletTau := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Real value of the star map:
`dirichletToReal (dirichletStar n) = n.re + (1 - Real.goldenRatio) * n.im`. -/
theorem dirichletToReal_dirichletStar_eq (n : DirichletInt) :
    dirichletToReal (dirichletStar n) = (n.re : ℝ) + (1 - Real.goldenRatio) * (n.im : ℝ) := by
  simp only [dirichletToReal_apply, dirichletStar_re, dirichletStar_im, Int.cast_add, Int.cast_neg]
  ring

/-- Alternative form of the star map using `1 - φ = -1 / φ`:
`dirichletToReal (dirichletStar n) = n.re - n.im / Real.goldenRatio`. -/
theorem dirichletToReal_dirichletStar_eq_sub_div (n : DirichletInt) :
    dirichletToReal (dirichletStar n) = (n.re : ℝ) - (n.im : ℝ) / Real.goldenRatio := by
  have hconj : Real.goldenConj = -Real.goldenRatio⁻¹ := by
    linarith [Real.inv_goldenRatio]
  rw [dirichletToReal_dirichletStar_eq, Real.one_sub_goldenConj, hconj, div_eq_mul_inv]
  ring

/-- The star automorphism `dirichletStar` is injective. -/
theorem dirichletStar_injective : Function.Injective dirichletStar :=
  dirichletStar.injective

/-- The composed real star map `n ↦ dirichletToReal (dirichletStar n)` is injective. -/
theorem dirichletToReal_star_injective :
    Function.Injective (fun n ↦ dirichletToReal (dirichletStar n)) :=
  dirichletToReal_injective.comp dirichletStar_injective

/-- Density of `dirichletStar` images in `ℝ`: every nonempty open interval `(a, b)` contains a
star image `dirichletToReal (dirichletStar n)`. -/
theorem exists_mem_dirichletStar_Ioo {a b : ℝ} (hab : a < b) :
    ∃ n : DirichletInt, dirichletToReal (dirichletStar n) ∈ Set.Ioo a b := by
  have hden : Dense (AddSubgroup.closure ({1 - Real.goldenRatio, 1} : Set ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one, Real.one_sub_goldenConj]
    exact Real.goldenConj_irrational
  obtain ⟨x, hx_mem, hx_Ioo⟩ := hden.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx_mem
  refine ⟨⟨k, m⟩, ?_⟩
  rw [dirichletToReal_dirichletStar_eq]
  simpa [zsmul_eq_mul, add_comm, mul_comm] using hx_Ioo

/-- Every nontrivial closed interval `[a, b]` (`a < b`) contains a star image
`dirichletToReal (dirichletStar n)`. -/
theorem exists_mem_dirichletStar_Icc {a b : ℝ} (hab : a < b) :
    ∃ n : DirichletInt, dirichletToReal (dirichletStar n) ∈ Set.Icc a b :=
  let ⟨n, hn⟩ := exists_mem_dirichletStar_Ioo hab
  ⟨n, Set.Ioo_subset_Icc_self hn⟩

/-- For any nonzero integer `m`, `(m : ℝ) / Real.goldenRatio` is not an integer. -/
theorem int_div_goldenRatio_ne_int {m : ℤ} (hm : m ≠ 0) (k : ℤ) :
    (m : ℝ) / Real.goldenRatio ≠ k := by
  intro h
  have hk : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, div_eq_zero_iff] at h
    rcases h with hm0 | hphi
    · exact hm (Int.cast_eq_zero.mp hm0)
    · exact Real.goldenRatio_ne_zero hphi
  apply Real.goldenRatio_irrational
  refine ⟨(m : ℚ) / (k : ℚ), ?_⟩
  push_cast
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hm_eq : (m : ℝ) = (k : ℝ) * Real.goldenRatio := by
    rwa [div_eq_iff Real.goldenRatio_ne_zero] at h
  rw [div_eq_iff hk']
  linarith

/-- For every integer `m`, `(m : ℝ) / Real.goldenRatio + 1 / 2` is not an integer. -/
theorem int_div_goldenRatio_add_half_ne_int {m : ℤ} (k : ℤ) :
    (m : ℝ) / Real.goldenRatio + 1 / 2 ≠ k := by
  intro h
  have hden : 2 * (k : ℝ) - 1 ≠ 0 := by
    exact_mod_cast show (2 * k - 1 : ℤ) ≠ 0 by omega
  have hmul : ((m : ℝ) / Real.goldenRatio + 1 / 2) * (2 * Real.goldenRatio) =
      (k : ℝ) * (2 * Real.goldenRatio) := congr_arg (· * (2 * Real.goldenRatio)) h
  have hdiv : (m : ℝ) / Real.goldenRatio * (2 * Real.goldenRatio) = 2 * (m : ℝ) := by
    calc
      (m : ℝ) / Real.goldenRatio * (2 * Real.goldenRatio)
          = 2 * (m : ℝ) * (Real.goldenRatio / Real.goldenRatio) := by ring
      _ = 2 * (m : ℝ) := by rw [div_self Real.goldenRatio_ne_zero, mul_one]
  have : 2 * (m : ℝ) = (2 * (k : ℝ) - 1) * Real.goldenRatio := by
    linarith [hmul, hdiv]
  apply Real.goldenRatio_irrational
  refine ⟨((2 * m : ℤ) : ℚ) / ((2 * k - 1 : ℤ) : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hden]
  linarith

/-- No star image `dirichletToReal (dirichletStar n)` equals `1 / 2`. -/
theorem dirichletToReal_dirichletStar_ne_half (n : DirichletInt) :
    dirichletToReal (dirichletStar n) ≠ 1 / 2 := by
  rw [dirichletToReal_dirichletStar_eq_sub_div]
  intro h
  apply int_div_goldenRatio_add_half_ne_int (m := n.im) n.re
  linarith

end DirichletRing

section ModelSet

/-- Cut-and-project model set associated with acceptance window `Ω : Set ℝ`:
$\mathcal{F}(\Omega) = \{n \in \mathbb{Z}[\tau] \mid n^* \in \Omega\}$. -/
@[expose] def fibModelSet (Ω : Set ℝ) : Set DirichletInt :=
  {n | dirichletToReal (dirichletStar n) ∈ Ω}

/-- Definitional unfolding of `fibModelSet`. -/
theorem fibModelSet_def (Ω : Set ℝ) :
    fibModelSet Ω = {n | dirichletToReal (dirichletStar n) ∈ Ω} :=
  rfl

/-- Membership characterization for `fibModelSet Ω`. -/
@[simp, grind =]
theorem mem_fibModelSet_iff {Ω : Set ℝ} {n : DirichletInt} :
    n ∈ fibModelSet Ω ↔ dirichletToReal (dirichletStar n) ∈ Ω :=
  Iff.rfl

/-- Geometric cut-and-project strip characterization: `⟨a, b⟩ ∈ fibModelSet (Set.Ioc c d)` iff
the lattice point `(a, b) ∈ ℤ²` lies in the strip `b / φ + c < a ≤ b / φ + d` bounded by two
parallel lines of slope `1 / φ`. -/
theorem mem_fibModelSet_Ioc_iff_strip {c d : ℝ} {a b : ℤ} :
    (⟨a, b⟩ : DirichletInt) ∈ fibModelSet (Set.Ioc c d) ↔
      (b : ℝ) / Real.goldenRatio + c < (a : ℝ) ∧
        (a : ℝ) ≤ (b : ℝ) / Real.goldenRatio + d := by
  rw [mem_fibModelSet_iff, dirichletToReal_dirichletStar_eq_sub_div, Set.mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩

/-- Characteristic function of the acceptance window `Ω : Set ℝ`, equal to `1` on `Ω` and `0`
outside `Ω`. -/
@[expose] noncomputable def fibChi (Ω : Set ℝ) (x : ℝ) : ℤ := by
  classical exact if x ∈ Ω then 1 else 0

/-- Definitional unfolding of `fibChi`. -/
theorem fibChi_def (Ω : Set ℝ) (x : ℝ) :
    fibChi Ω x = by classical exact if x ∈ Ω then 1 else 0 :=
  rfl

/-- `fibChi Ω x = 1` when `x ∈ Ω`. -/
@[simp, grind =]
theorem fibChi_of_mem {Ω : Set ℝ} {x : ℝ} (hx : x ∈ Ω) : fibChi Ω x = 1 := by
  classical simp [fibChi_def, hx]

/-- `fibChi Ω x = 0` when `x ∉ Ω`. -/
@[simp, grind =]
theorem fibChi_of_notMem {Ω : Set ℝ} {x : ℝ} (hx : x ∉ Ω) : fibChi Ω x = 0 := by
  classical simp [fibChi_def, hx]

/-- `fibChi Ω x = 1` if and only if `x ∈ Ω`. -/
@[simp, grind =]
theorem fibChi_eq_one_iff {Ω : Set ℝ} {x : ℝ} : fibChi Ω x = 1 ↔ x ∈ Ω := by
  classical simp [fibChi_def]

/-- `fibChi Ω x = 0` if and only if `x ∉ Ω`. -/
@[simp, grind =]
theorem fibChi_eq_zero_iff {Ω : Set ℝ} {x : ℝ} : fibChi Ω x = 0 ↔ x ∉ Ω := by
  classical simp [fibChi_def]

/-- `fibChi Ω (dirichletToReal (dirichletStar n)) = 1` if and only if `n ∈ fibModelSet Ω`. -/
theorem fibChi_dirichletStar_eq_one_iff {Ω : Set ℝ} {n : DirichletInt} :
    fibChi Ω (dirichletToReal (dirichletStar n)) = 1 ↔ n ∈ fibModelSet Ω := by
  simp

/-- Explicit parametrization of the Fibonacci-chain quasicrystal:
$\mathcal{F}_{\alpha,\beta}(m) = \lfloor m / \tau + \alpha \rfloor + m \tau + \beta$. -/
@[expose] noncomputable def fibExplicit (α : ℝ) (β : ℤ) (m : ℤ) : DirichletInt :=
  ⟨⌊(m : ℝ) / Real.goldenRatio + α⌋ + β, m⟩

/-- Definitional unfolding of `fibExplicit`. -/
theorem fibExplicit_def (α : ℝ) (β m : ℤ) :
    fibExplicit α β m = ⟨⌊(m : ℝ) / Real.goldenRatio + α⌋ + β, m⟩ :=
  rfl

/-- Real part of `fibExplicit α β m` is `⌊m / Real.goldenRatio + α⌋ + β`. -/
@[simp, grind =]
theorem fibExplicit_re (α : ℝ) (β m : ℤ) :
    (fibExplicit α β m).re = ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β :=
  rfl

/-- Imaginary part of `fibExplicit α β m` is `m`. -/
@[simp, grind =]
theorem fibExplicit_im (α : ℝ) (β m : ℤ) : (fibExplicit α β m).im = m :=
  rfl

/-- Every point `fibExplicit α β m` has star image in the half-open window
`(-1 + α + β, α + β]`. -/
theorem fibExplicit_star_mem_Ioc (α : ℝ) (β m : ℤ) :
    dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β) := by
  rw [dirichletToReal_dirichletStar_eq_sub_div, fibExplicit_re, fibExplicit_im]
  have hlo := Int.floor_le ((m : ℝ) / Real.goldenRatio + α)
  have hhi := Int.lt_floor_add_one ((m : ℝ) / Real.goldenRatio + α)
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The model set with acceptance window `(-1 + α + β, α + β]` equals the range of
`fibExplicit α β`. -/
theorem fibModelSet_Ioc_eq_range_fibExplicit (α : ℝ) (β : ℤ) :
    fibModelSet (Set.Ioc (-1 + α + β) (α + β)) = Set.range (fibExplicit α β) := by
  ext n
  constructor
  · intro hn
    rw [mem_fibModelSet_iff, dirichletToReal_dirichletStar_eq_sub_div, Set.mem_Ioc] at hn
    have hfloor : ⌊(n.im : ℝ) / Real.goldenRatio + α⌋ = n.re - β := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    refine ⟨n.im, ?_⟩
    ext
    · simp [hfloor]
    · simp
  · rintro ⟨m, rfl⟩
    exact fibExplicit_star_mem_Ioc α β m

/-- The explicit parametrization `fibExplicit α β` is injective. -/
theorem fibExplicit_injective (α : ℝ) (β : ℤ) : Function.Injective (fibExplicit α β) := by
  intro m₁ m₂ h
  have him := congr_arg QuadraticAlgebra.im h
  simpa using him

/-- Explicit bijection between `ℤ` and `fibModelSet (Set.Ioc (-1 + α + β) (α + β))`. -/
@[expose] noncomputable def fibExplicitEquiv (α : ℝ) (β : ℤ) :
    ℤ ≃ fibModelSet (Set.Ioc (-1 + α + β) (α + β)) where
  toFun m := ⟨fibExplicit α β m, fibExplicit_star_mem_Ioc α β m⟩
  invFun x := x.val.im
  left_inv m := rfl
  right_inv x := by
    apply Subtype.ext
    obtain ⟨m, hm⟩ := (fibModelSet_Ioc_eq_range_fibExplicit α β).subset x.property
    have hxm : m = x.val.im := by
      have him := congr_arg QuadraticAlgebra.im hm
      simpa using him
    simpa [hxm] using hm

/-- Underlying `DirichletInt` value of `fibExplicitEquiv α β m` is `fibExplicit α β m`. -/
@[simp, grind =]
theorem fibExplicitEquiv_apply (α : ℝ) (β m : ℤ) :
    (fibExplicitEquiv α β m : DirichletInt) = fibExplicit α β m :=
  rfl

/-- Inverse of `fibExplicitEquiv α β` projects to the imaginary coefficient `.im`. -/
@[simp, grind =]
theorem fibExplicitEquiv_symm_apply (α : ℝ) (β : ℤ)
    (x : fibModelSet (Set.Ioc (-1 + α + β) (α + β))) :
    (fibExplicitEquiv α β).symm x = (x : DirichletInt).im :=
  rfl

/-- Palindrome symmetry of `fibExplicit (1 / 2) 0`: negating the index negates the point. -/
theorem fibExplicit_half_zero_neg (m : ℤ) :
    fibExplicit (1 / 2) 0 (-m) = -fibExplicit (1 / 2) 0 m := by
  set x : ℝ := (m : ℝ) / Real.goldenRatio + 1 / 2
  set k : ℤ := ⌊x⌋
  have hne : x ≠ k := int_div_goldenRatio_add_half_ne_int k
  have hle : (k : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hkl : (k : ℝ) < x := lt_of_le_of_ne hle hne.symm
  have hneg : ⌊-(m : ℝ) / Real.goldenRatio + 1 / 2⌋ = -k := by
    have hrew : -(m : ℝ) / Real.goldenRatio + 1 / 2 = 1 - x := by
      dsimp only [x]
      ring
    rw [hrew, Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  ext
  · simp only [fibExplicit_re, Int.cast_neg, add_zero, QuadraticAlgebra.re_neg]
    exact hneg
  · simp

/-- Fundamental floor/star congruence for `fibExplicit`:
`(f(n) + f(m)) - f(n + m) = ⌊n / φ + α⌋ + ⌊m / φ + α⌋ + β - ⌊(n + m) / φ + α⌋ ∈ ℤ`. -/
theorem fibExplicit_star_add_sub_mem_int (α : ℝ) (β n m : ℤ) :
    (dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m))) -
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) =
      ((⌊(n : ℝ) / Real.goldenRatio + α⌋ + ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β -
        ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋ : ℤ) : ℝ) := by
  simp only [dirichletToReal_dirichletStar_eq_sub_div, fibExplicit_re, fibExplicit_im,
    Int.cast_add, Int.cast_sub]
  ring

/-- Window-closure law: if `f(n) + f(m) ∈ Set.Ioc (-1 + α + β) (α + β)`, then
`f(n) + f(m) = f(n + m)`. -/
theorem fibExplicit_star_add_eq_of_mem_Ioc {α : ℝ} {β n m : ℤ}
    (h : dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β)) :
    dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) =
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) := by
  let d : ℤ := ⌊(n : ℝ) / Real.goldenRatio + α⌋ + ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β -
    ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋
  have hxy : (dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m))) -
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) = (d : ℝ) :=
    fibExplicit_star_add_sub_mem_int α β n m
  have hy := fibExplicit_star_mem_Ioc α β (n + m)
  rw [Set.mem_Ioc] at h hy
  have hd_int : (-1 : ℤ) < d ∧ d < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < d),
    by exact_mod_cast (by linarith : (d : ℝ) < 1)⟩
  have hd0 : d = 0 := by omega
  rw [hd0, Int.cast_zero] at hxy
  exact sub_eq_zero.mp hxy

/-- Monotonicity of `n ↦ (fibExplicit α β n).re`. -/
theorem fibExplicit_re_mono (α : ℝ) (β : ℤ) :
    Monotone (fun n : ℤ ↦ (fibExplicit α β n).re) := fun _ _ hab ↦ by
  simp only [fibExplicit_re, add_le_add_iff_right]
  refine Int.floor_mono ?_
  gcongr

/-- Strict monotonicity of `n ↦ n + (fibExplicit α β n).re`. -/
theorem add_fibExplicit_re_strictMono (α : ℝ) (β : ℤ) :
    StrictMono (fun n : ℤ ↦ n + (fibExplicit α β n).re) := fun _ _ hab ↦
  add_lt_add_of_lt_of_le hab (fibExplicit_re_mono α β hab.le)

/-- Strict monotonicity of `n ↦ 2 * n + (fibExplicit α β n).re`. -/
theorem two_mul_add_fibExplicit_re_strictMono (α : ℝ) (β : ℤ) :
    StrictMono (fun n : ℤ ↦ 2 * n + (fibExplicit α β n).re) := fun _ _ hab ↦
  add_lt_add_of_lt_of_le (by omega) (fibExplicit_re_mono α β hab.le)

end ModelSet

section Quasiaddition

/-- Quasiaddition on `DirichletInt`: $n \vdash m = \tau^2 n - \tau m$. -/
@[expose] def dirichletQuasiAdd (n m : DirichletInt) : DirichletInt :=
  dirichletTau ^ 2 * n - dirichletTau * m

/-- Definitional unfolding of `dirichletQuasiAdd`. -/
theorem dirichletQuasiAdd_def (n m : DirichletInt) :
    dirichletQuasiAdd n m = dirichletTau ^ 2 * n - dirichletTau * m :=
  rfl

/-- Real coordinate of `dirichletQuasiAdd n m`: `n.re + n.im - m.im`. -/
@[simp, grind =]
theorem dirichletQuasiAdd_re (n m : DirichletInt) :
    (dirichletQuasiAdd n m).re = n.re + n.im - m.im := by
  simp [dirichletQuasiAdd_def, sq]

/-- Imaginary coordinate of `dirichletQuasiAdd n m`: `n.re + 2 * n.im - m.re - m.im`. -/
@[simp, grind =]
theorem dirichletQuasiAdd_im (n m : DirichletInt) :
    (dirichletQuasiAdd n m).im = n.re + 2 * n.im - m.re - m.im := by
  simp [dirichletQuasiAdd_def, sq]
  ring

/-- Quasiaddition on `ℝ`: $x \vdash y = \varphi^2 x - \varphi y$. -/
@[expose] noncomputable def realQuasiAdd (x y : ℝ) : ℝ :=
  Real.goldenRatio ^ 2 * x - Real.goldenRatio * y

/-- Definitional unfolding of `realQuasiAdd`. -/
theorem realQuasiAdd_def (x y : ℝ) :
    realQuasiAdd x y = Real.goldenRatio ^ 2 * x - Real.goldenRatio * y :=
  rfl

/-- Real quasiaddition is idempotent: `realQuasiAdd x x = x`. -/
@[simp, grind =]
theorem realQuasiAdd_self (x : ℝ) : realQuasiAdd x x = x := by
  rw [realQuasiAdd_def, Real.goldenRatio_sq]
  ring

/-- The embedding `dirichletToReal` intertwines `dirichletQuasiAdd` and `realQuasiAdd`. -/
theorem dirichletToReal_dirichletQuasiAdd (n m : DirichletInt) :
    dirichletToReal (dirichletQuasiAdd n m) =
      realQuasiAdd (dirichletToReal n) (dirichletToReal m) := by
  rw [dirichletQuasiAdd_def, realQuasiAdd_def]
  simp only [map_sub, map_mul, map_pow]
  rw [dirichletToReal_dirichletTau]

/-- `dirichletQuasiAdd` is not commutative. -/
theorem dirichletQuasiAdd_not_comm :
    ¬ ∀ n m : DirichletInt, dirichletQuasiAdd n m = dirichletQuasiAdd m n :=
  not_forall.mpr ⟨1, not_forall.mpr ⟨0, by decide⟩⟩

/-- `dirichletQuasiAdd` is not associative. -/
theorem dirichletQuasiAdd_not_assoc :
    ¬ ∀ n m p : DirichletInt,
      dirichletQuasiAdd (dirichletQuasiAdd n m) p =
        dirichletQuasiAdd n (dirichletQuasiAdd m p) :=
  not_forall.mpr ⟨1, not_forall.mpr ⟨0, not_forall.mpr ⟨0, by decide⟩⟩⟩

/-- Flexibility identity for `dirichletQuasiAdd`:
$n \vdash (m \vdash n) = (n \vdash m) \vdash n$. -/
theorem dirichletQuasiAdd_flexible (n m : DirichletInt) :
    dirichletQuasiAdd n (dirichletQuasiAdd m n) = dirichletQuasiAdd (dirichletQuasiAdd n m) n := by
  ext <;> simp <;> ring

/-- Idempotency for `dirichletQuasiAdd`: $n \vdash n = n$. -/
@[simp, grind =]
theorem dirichletQuasiAdd_self (n : DirichletInt) : dirichletQuasiAdd n n = n := by
  ext
  · simp
  · simp; ring

/-- Left reflection identity for `dirichletQuasiAdd`:
$n \vdash (n \vdash m) = m \vdash n$. -/
theorem dirichletQuasiAdd_left_self_left (n m : DirichletInt) :
    dirichletQuasiAdd n (dirichletQuasiAdd n m) = dirichletQuasiAdd m n := by
  ext <;> simp <;> ring

/-- Translation equivariance for `dirichletQuasiAdd`:
$(n + p) \vdash (m + p) = (n \vdash m) + p$. -/
theorem dirichletQuasiAdd_add_right (n m p : DirichletInt) :
    dirichletQuasiAdd (n + p) (m + p) = dirichletQuasiAdd n m + p := by
  ext <;> simp <;> ring

/-- Symmetrized sum identity for `dirichletQuasiAdd`: $(n \vdash m) + (m \vdash n) = n + m$. -/
theorem dirichletQuasiAdd_add_swap (n m : DirichletInt) :
    dirichletQuasiAdd n m + dirichletQuasiAdd m n = n + m := by
  ext <;> simp <;> ring

/-- Skew difference identity for `dirichletQuasiAdd`:
$(n \vdash m) - (m \vdash n) = (n - m) \vdash (m - n)$. -/
theorem dirichletQuasiAdd_sub_swap (n m : DirichletInt) :
    dirichletQuasiAdd n m - dirichletQuasiAdd m n = dirichletQuasiAdd (n - m) (m - n) := by
  ext <;> simp <;> ring

/-- Star-map compatibility for quasiaddition in `DirichletInt`. -/
theorem dirichletStar_dirichletQuasiAdd (n m : DirichletInt) :
    dirichletStar (dirichletQuasiAdd n m) =
      (1 - dirichletTau) ^ 2 * dirichletStar n - (1 - dirichletTau) * dirichletStar m := by
  rw [dirichletQuasiAdd_def, map_sub, map_mul, map_pow, map_mul, dirichletStar_dirichletTau]

/-- Real star image of `dirichletQuasiAdd n m` expressed as a convex combination of the real star
images of `n` and `m` with weights `(1 - φ) ^ 2` and `φ - 1`. -/
theorem dirichletToReal_dirichletStar_dirichletQuasiAdd_convex (n m : DirichletInt) :
    dirichletToReal (dirichletStar (dirichletQuasiAdd n m)) =
      (1 - Real.goldenRatio) ^ 2 * dirichletToReal (dirichletStar n) +
        (Real.goldenRatio - 1) * dirichletToReal (dirichletStar m) := by
  rw [dirichletStar_dirichletQuasiAdd]
  simp only [map_sub, map_mul, map_pow, map_one]
  rw [dirichletToReal_dirichletTau]
  ring

/-- Every Fibonacci-chain model set with a convex acceptance window `Ω` is closed under
`dirichletQuasiAdd`. -/
theorem dirichletQuasiAdd_mem_fibModelSet {Ω : Set ℝ} (hΩ : Convex ℝ Ω) {x y : DirichletInt}
    (hx : x ∈ fibModelSet Ω) (hy : y ∈ fibModelSet Ω) :
    dirichletQuasiAdd x y ∈ fibModelSet Ω := by
  rw [mem_fibModelSet_iff, dirichletToReal_dirichletStar_dirichletQuasiAdd_convex]
  have ha : 0 ≤ (1 - Real.goldenRatio) ^ 2 := sq_nonneg _
  have hb : 0 ≤ Real.goldenRatio - 1 := sub_nonneg.mpr Real.one_lt_goldenRatio.le
  have hab : (1 - Real.goldenRatio) ^ 2 + (Real.goldenRatio - 1) = 1 := by
    linarith [Real.goldenRatio_sq]
  simpa [smul_eq_mul] using hΩ hx hy ha hb hab

/-- Closed-form index formula for `dirichletQuasiAdd` on `fibExplicit α β`. -/
theorem dirichletQuasiAdd_fibExplicit (α : ℝ) (β : ℤ) (n m : ℤ) :
    dirichletQuasiAdd (fibExplicit α β n) (fibExplicit α β m) =
      fibExplicit α β ((fibExplicit α β n).re - (fibExplicit α β m).re + 2 * n - m) := by
  set Ω : Set ℝ := Set.Ioc (-1 + α + β) (α + β)
  have hx : fibExplicit α β n ∈ fibModelSet Ω := fibExplicit_star_mem_Ioc α β n
  have hy : fibExplicit α β m ∈ fibModelSet Ω := fibExplicit_star_mem_Ioc α β m
  have hz : dirichletQuasiAdd (fibExplicit α β n) (fibExplicit α β m) ∈ fibModelSet Ω :=
    dirichletQuasiAdd_mem_fibModelSet (convex_Ioc _ _) hx hy
  rw [fibModelSet_Ioc_eq_range_fibExplicit] at hz
  obtain ⟨k, hk⟩ := hz
  have him : k = (fibExplicit α β n).re - (fibExplicit α β m).re + 2 * n - m := by
    have him_eq := congr_arg QuadraticAlgebra.im hk
    simp only [fibExplicit_im, dirichletQuasiAdd_im] at him_eq
    linarith
  rw [← hk, him]

end Quasiaddition

end

end PaperLib.GoldenRatioExpansion
