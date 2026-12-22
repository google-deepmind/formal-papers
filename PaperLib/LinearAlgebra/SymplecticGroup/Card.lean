module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.SymplecticGroup.BlockSucc

/-!
# Cardinality of Finite Symplectic Groups

This module computes the cardinality of the matrix symplectic group
`Matrix.symplecticGroup (Fin g) K` (and the coordinate-paired realization
`TauCeti.GLSymplecticFin g K`) over any finite field `K` via the transitive action on hyperbolic
pairs and the block-inclusion stabilizer isomorphism. All proofs hold under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder`: the closed-form order formula
  $q^{g^2} \prod_{k=1}^{g} (q^{2k} - 1)$ for $\mathrm{Sp}_{2g}(\mathbb{F}_q)$.
- `PaperLib.Matrix.SymplecticGroup.stdSympForm`: the canonical symplectic bilinear pairing
  $u \cdot (J v)$ on `(Fin g ⊕ Fin g) → K`.

## Main results

- `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder_def`,
  `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder_zero`,
  `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder_succ`,
  `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder_pos`,
  `PaperLib.Matrix.SymplecticGroup.symplecticGroupOrder_eq_prod_range`: base, inductive step,
  positivity, and zero-indexed product representation
  $\prod_{j=0}^{g-1} (q^{2j+2} - 1) q^{2j+1}$ for `symplecticGroupOrder`.
- `PaperLib.Matrix.SymplecticGroup.stdSympForm_def`,
  `PaperLib.Matrix.SymplecticGroup.stdSympForm_mulVec`,
  `PaperLib.Matrix.SymplecticGroup.stdSympForm_self`,
  `PaperLib.Matrix.SymplecticGroup.stdSympForm_antisymm`: symplectic invariance, alternation, and
  skew-symmetry of `stdSympForm`.
- `PaperLib.Matrix.SymplecticGroup.natCard_eq`,
  `PaperLib.Matrix.SymplecticGroup.natCard_GLSymplecticFin`,
  `PaperLib.Matrix.SymplecticGroup.natCard_zmod_prime`,
  `PaperLib.Matrix.SymplecticGroup.natCard_zmod_prime_eq_order`,
  `PaperLib.Matrix.SymplecticGroup.natCard_zero`,
  `PaperLib.Matrix.SymplecticGroup.natCard_one`,
  `PaperLib.Matrix.SymplecticGroup.natCard_two`,
  `PaperLib.Matrix.SymplecticGroup.natCard_zmod_three_one`,
  `PaperLib.Matrix.SymplecticGroup.natCard_zmod_three_two`: exact cardinality of
  `Matrix.symplecticGroup (Fin g) K` and `TauCeti.GLSymplecticFin g K` over any finite field `K`,
  prime-field specializations over `ZMod q`, low-genus formulas, and nontrivial evaluations over
  `ZMod 3`.

## References

- E. Artin, *Geometric Algebra*, Interscience Publishers, New York, 1957, Chapter III, §4.
- D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 8.
- L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, 2001, DOI `10.1090/gsm/039`.
- F. Dalla Piazza and B. van Geemen, "Siegel modular forms and finite symplectic groups",
  *Advances in Theoretical and Mathematical Physics* 13 (2009), no. 6,
  DOI `10.4310/atmp.2009.v13.n6.a4`.
-/

public section

namespace PaperLib.Matrix.SymplecticGroup

open _root_.Matrix

/-! ### Part 1: The Symplectic Group Order Formula -/

/-- The order formula $q^{g^2} \prod_{k=1}^{g} (q^{2k} - 1)$ for the symplectic group
$\mathrm{Sp}_{2g}(\mathbb{F}_q)$. -/
@[expose]
def symplecticGroupOrder (q g : ℕ) : ℕ :=
  q ^ (g ^ 2) * ∏ k ∈ Finset.Icc 1 g, (q ^ (2 * k) - 1)

/-- Definitional unfolding of `symplecticGroupOrder`. -/
lemma symplecticGroupOrder_def (q g : ℕ) :
    symplecticGroupOrder q g = q ^ (g ^ 2) * ∏ k ∈ Finset.Icc 1 g, (q ^ (2 * k) - 1) :=
  rfl

/-- At genus `0`, the symplectic group order formula evaluates to `1`. -/
@[simp, grind =]
lemma symplecticGroupOrder_zero (q : ℕ) : symplecticGroupOrder q 0 = 1 := by
  simp [symplecticGroupOrder]

/-- Inductive step of `symplecticGroupOrder`: advancing from `g` to `g + 1` multiplies by
$(q^{2g+2} - 1) q^{2g+1}$. -/
@[simp, grind =]
lemma symplecticGroupOrder_succ (q g : ℕ) :
    symplecticGroupOrder q (g + 1) =
      (q ^ (2 * g + 2) - 1) * q ^ (2 * g + 1) * symplecticGroupOrder q g := by
  rw [symplecticGroupOrder_def, symplecticGroupOrder_def]
  have hIcc : Finset.Icc 1 (g + 1) = insert (g + 1) (Finset.Icc 1 g) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : g + 1 ∉ Finset.Icc 1 g := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem]
  have hexp : (g + 1) ^ 2 = g ^ 2 + (2 * g + 1) := by ring
  have hmul2 : 2 * (g + 1) = 2 * g + 2 := by ring
  rw [hexp, pow_add, hmul2]
  ring

/-- For `2 ≤ q` and every genus `g`, `symplecticGroupOrder q g` is strictly positive. -/
theorem symplecticGroupOrder_pos {q : ℕ} (hq : 2 ≤ q) (g : ℕ) :
    0 < symplecticGroupOrder q g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [symplecticGroupOrder_succ]
    have hq_pos : 0 < q := by omega
    have hpow_gt : 1 < q ^ (2 * g + 2) := one_lt_pow₀ (by omega : 1 < q) (by omega)
    exact mul_pos (mul_pos (Nat.sub_pos_of_lt hpow_gt) (pow_pos hq_pos _)) ih

/-- Zero-indexed product representation of `symplecticGroupOrder`:
`symplecticGroupOrder q g = ∏ j ∈ Finset.range g, (q ^ (2 * j + 2) - 1) * q ^ (2 * j + 1)`. -/
theorem symplecticGroupOrder_eq_prod_range (q g : ℕ) :
    symplecticGroupOrder q g = ∏ j ∈ Finset.range g, (q ^ (2 * j + 2) - 1) * q ^ (2 * j + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [symplecticGroupOrder_succ, Finset.prod_range_succ, ih, mul_comm]

/-! ### Part 2: The Standard Symplectic Bilinear Pairing -/

section StdSympForm

/-- The standard symplectic bilinear pairing $\omega(u, v) = u \cdot (J v)$ on
`(Fin g ⊕ Fin g) → K`, defined via Mathlib's `Matrix.J (Fin g) K`. -/
@[expose]
def stdSympForm (g : ℕ) (K : Type*) [CommRing K] (u v : (Fin g ⊕ Fin g) → K) : K :=
  dotProduct u ((Matrix.J (Fin g) K).mulVec v)

/-- Definitional unfolding of `stdSympForm`. -/
lemma stdSympForm_def (g : ℕ) (K : Type*) [CommRing K] (u v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K u v = dotProduct u ((Matrix.J (Fin g) K).mulVec v) :=
  rfl

variable {K : Type*} [CommRing K]

/-- Every symplectic matrix preserves `stdSympForm` under left multiplication `mulVec`. -/
@[simp, grind =]
lemma stdSympForm_mulVec {g : ℕ} (A : Matrix.symplecticGroup (Fin g) K)
    (u v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K ((A : Matrix _ _ K).mulVec u) ((A : Matrix _ _ K).mulVec v) =
      stdSympForm g K u v := by
  rw [stdSympForm_def, stdSympForm_def]
  have hA : (A : Matrix _ _ K)ᵀ * Matrix.J (Fin g) K * (A : Matrix _ _ K) =
      Matrix.J (Fin g) K :=
    _root_.SymplecticGroup.mem_iff'.mp A.property
  calc
    dotProduct ((A : Matrix _ _ K).mulVec u)
        ((Matrix.J (Fin g) K).mulVec ((A : Matrix _ _ K).mulVec v))
        = dotProduct (Matrix.vecMul u (A : Matrix _ _ K)ᵀ)
            ((Matrix.J (Fin g) K).mulVec ((A : Matrix _ _ K).mulVec v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct u
          ((A : Matrix _ _ K)ᵀ.mulVec
            ((Matrix.J (Fin g) K).mulVec ((A : Matrix _ _ K).mulVec v))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct u
          (((A : Matrix _ _ K)ᵀ * Matrix.J (Fin g) K * (A : Matrix _ _ K)).mulVec v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u ((Matrix.J (Fin g) K).mulVec v) := by
          rw [hA]

/-- The standard symplectic form is alternating: $\omega(u, u) = 0$ in every characteristic. -/
@[simp, grind =]
lemma stdSympForm_self {g : ℕ} (u : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K u u = 0 := by
  rw [stdSympForm_def, ← Matrix.toBilin'_apply']
  exact Matrix.isAlt_toBilin'_J (Fin g) K u

/-- The standard symplectic form is skew-symmetric: $\omega(u, v) = -\omega(v, u)$. -/
lemma stdSympForm_antisymm {g : ℕ} (u v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K u v = -stdSympForm g K v u := by
  rw [stdSympForm_def, stdSympForm_def]
  calc
    dotProduct u ((Matrix.J (Fin g) K).mulVec v)
        = dotProduct ((Matrix.J (Fin g) K).mulVec v) u := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul v (Matrix.J (Fin g) K)ᵀ) u := by
      rw [Matrix.vecMul_transpose]
    _ = dotProduct v ((Matrix.J (Fin g) K)ᵀ.mulVec u) := by
      rw [← Matrix.dotProduct_mulVec]
    _ = -dotProduct v ((Matrix.J (Fin g) K).mulVec u) := by
      rw [Matrix.J_transpose, Matrix.neg_mulVec, dotProduct_neg]

end StdSympForm

/-! ### Part 3: Hyperbolic Pairs and Orbit–Stabilizer Induction -/

section Cardinality

/-- A hyperbolic pair in `(Fin (g + 1) ⊕ Fin (g + 1)) → K` for `stdSympForm`: an ordered pair
`(u, v)` with $\omega(u, v) = 1$. -/
private abbrev HypPair (g : ℕ) (K : Type*) [CommRing K] :=
  { p : ((Fin (g + 1) ⊕ Fin (g + 1)) → K) × ((Fin (g + 1) ⊕ Fin (g + 1)) → K) //
    stdSympForm (g + 1) K p.1 p.2 = 1 }

/-- The standard hyperbolic pair `(e_{inr (last g)}, e_{inl (last g)})` satisfies
`stdSympForm (g + 1) K (e_{inr (last g)}) (e_{inl (last g)}) = 1`. -/
private def baseHypPair (g : ℕ) (K : Type*) [CommRing K] : HypPair g K :=
  ⟨(Pi.single (Sum.inr (Fin.last g)) 1, Pi.single (Sum.inl (Fin.last g)) 1), by
    rw [stdSympForm_def, Matrix.mulVec_single_one, single_dotProduct, one_mul]
    simp [Matrix.J]⟩

/-- Left action of `Matrix.symplecticGroup (Fin (g + 1)) K` on hyperbolic pairs via `mulVec`. -/
private instance instMulActionHypPair (g : ℕ) (K : Type*) [CommRing K] :
    MulAction (Matrix.symplecticGroup (Fin (g + 1)) K) (HypPair g K) where
  smul A p :=
    ⟨((A : Matrix _ _ K).mulVec p.val.1, (A : Matrix _ _ K).mulVec p.val.2), by
      rw [stdSympForm_mulVec, p.property]⟩
  one_smul p := Subtype.ext (Prod.ext (Matrix.one_mulVec p.val.1) (Matrix.one_mulVec p.val.2))
  mul_smul A B p :=
    Subtype.ext (Prod.ext (Matrix.mulVec_mulVec p.val.1 _ _).symm
      (Matrix.mulVec_mulVec p.val.2 _ _).symm)

variable {K : Type*} [Field K]

/-- The standard bilinear form `Matrix.toBilin' (Matrix.J (Fin g) K)` evaluates to
`stdSympForm g K`. -/
private lemma toBilin'_J_apply (g : ℕ) (u v : (Fin g ⊕ Fin g) → K) :
    Matrix.toBilin' (Matrix.J (Fin g) K) u v = stdSympForm g K u v := by
  rw [Matrix.toBilin'_apply', stdSympForm_def]

/-- The symplectic group acts transitively on hyperbolic pairs: any `(u, v)` with
`stdSympForm (g + 1) K u v = 1` is the image of `baseHypPair g K` under a symplectic matrix. -/
private lemma exists_smul_baseHypPair_eq (g : ℕ) (p : HypPair g K) :
    ∃ A : Matrix.symplecticGroup (Fin (g + 1)) K, A • baseHypPair g K = p := by
  classical
  set B : LinearMap.BilinForm K ((Fin (g + 1) ⊕ Fin (g + 1)) → K) :=
    Matrix.toBilin' (Matrix.J (Fin (g + 1)) K)
  have hAlt : B.IsAlt := Matrix.isAlt_toBilin'_J (Fin (g + 1)) K
  have hNd : B.Nondegenerate := Matrix.nondegenerate_toBilin'_J (Fin (g + 1)) K
  set f := p.val.1
  set e := p.val.2
  have hfe : B f e = 1 := by
    rw [toBilin'_J_apply]
    exact p.property
  -- Find a symplectic basis `c` on the orthogonal complement of `span {e, f}`.
  set Z := B.orthogonal (Submodule.span K ({e, f} : Set _))
  have hZ_alt : (B.restrict Z).IsAlt := fun z ↦ hAlt z
  have hZ_nd : (B.restrict Z).Nondegenerate :=
    hAlt.restrict_nondegenerate_orthogonal_span_pair hfe hNd
  obtain ⟨m, c, hc⟩ := hZ_alt.exists_basis_toMatrix_eq_J hZ_nd
  have hm : m = g := by
    have hef : B e f ≠ 0 := by
      rw [hAlt.apply_eq_neg_one_of_apply_eq_one hfe]
      exact neg_ne_zero.mpr one_ne_zero
    have h1 := hAlt.finrank_orthogonal_span_pair_add_two hef
    have h2 : Module.finrank K Z = Fintype.card (Fin m ⊕ Fin m) :=
      Module.finrank_eq_card_basis c
    have h3 : Module.finrank K ((Fin (g + 1) ⊕ Fin (g + 1)) → K) =
        Fintype.card (Fin (g + 1) ⊕ Fin (g + 1)) :=
      Module.finrank_pi K
    change Module.finrank K Z + 2 = Module.finrank K ((Fin (g + 1) ⊕ Fin (g + 1)) → K) at h1
    rw [h2, h3] at h1
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    omega
  subst m
  have hc' : ∀ x y, B (c x) (c y) = Matrix.J (Fin g) K x y := fun x y ↦ by
    rw [← hc, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply]
  -- Adjoin `(e, f)` at index `0`, then reindex so `0` moves to `Fin.last g`.
  obtain ⟨b, hb, hbd⟩ :=
    hAlt.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hfe c hc'
  -- Build a bijection `σ : Fin (g + 1) ≃ Fin (g + 1)` with `σ (Fin.last g) = 0`.
  let σ : Fin (g + 1) ≃ Fin (g + 1) := Equiv.swap (Fin.last g) 0
  let d : Fin (g + 1) ⊕ Fin (g + 1) → ((Fin (g + 1) ⊕ Fin (g + 1)) → K) :=
    fun x ↦ b (Sum.map σ σ x)
  -- The matrix `M` whose columns are `d x` satisfies `Mᵀ * J * M = J`.
  let M : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) K :=
    Matrix.of fun i j ↦ d j i
  have hM_mulVec_single : ∀ j, M.mulVec (Pi.single j 1) = d j := fun j ↦ by
    ext i
    simp [M]
  have hM_mem : M ∈ Matrix.symplecticGroup (Fin (g + 1)) K := by
    rw [_root_.SymplecticGroup.mem_iff']
    ext x y
    have hxy : (Mᵀ * Matrix.J (Fin (g + 1)) K * M) x y = B (d x) (d y) := by
      rw [toBilin'_J_apply, stdSympForm_def]
      rw [← hM_mulVec_single x, ← hM_mulVec_single y]
      calc
        (Mᵀ * Matrix.J (Fin (g + 1)) K * M) x y
            = dotProduct (Pi.single x (1 : K))
                ((Mᵀ * Matrix.J (Fin (g + 1)) K * M).mulVec (Pi.single y 1)) := by
              rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
              rfl
        _ = dotProduct (Pi.single x (1 : K))
              (Mᵀ.mulVec ((Matrix.J (Fin (g + 1)) K).mulVec (M.mulVec (Pi.single y 1)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Matrix.vecMul (Pi.single x (1 : K)) Mᵀ)
              ((Matrix.J (Fin (g + 1)) K).mulVec (M.mulVec (Pi.single y 1))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct (M.mulVec (Pi.single x 1))
              ((Matrix.J (Fin (g + 1)) K).mulVec (M.mulVec (Pi.single y 1))) := by
              rw [Matrix.vecMul_transpose]
    rw [hxy]
    have hB_d : B (d x) (d y) = Matrix.J (Fin (g + 1)) K (Sum.map σ σ x) (Sum.map σ σ y) :=
      hb (Sum.map σ σ x) (Sum.map σ σ y)
    rw [hB_d]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Matrix.J, Matrix.one_apply, σ.injective.eq_iff]
  refine ⟨⟨M, hM_mem⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change M.mulVec (Pi.single (Sum.inr (Fin.last g)) 1) = f
    rw [hM_mulVec_single]
    simp [d, σ, hbd]
  · change M.mulVec (Pi.single (Sum.inl (Fin.last g)) 1) = e
    rw [hM_mulVec_single]
    simp [d, σ, hbd]

/-- The stabilizer of `baseHypPair g K` in `Matrix.symplecticGroup (Fin (g + 1)) K` has the same
cardinality as `Matrix.symplecticGroup (Fin g) K`, via `TauCeti.symplecticBlockSucc`. -/
private lemma natCard_stabilizer_baseHypPair (g : ℕ) :
    Nat.card (MulAction.stabilizer (Matrix.symplecticGroup (Fin (g + 1)) K) (baseHypPair g K)) =
      Nat.card (Matrix.symplecticGroup (Fin g) K) := by
  let f : Matrix.symplecticGroup (Fin g) K →
      MulAction.stabilizer (Matrix.symplecticGroup (Fin (g + 1)) K) (baseHypPair g K) :=
    fun h ↦ ⟨TauCeti.symplecticBlockSucc g K h, by
      have hfix := (TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single g K
        (TauCeti.symplecticBlockSucc g K h)).mp ⟨h, rfl⟩
      exact Subtype.ext (Prod.ext hfix.2 hfix.1)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro h₁ h₂ heq
      exact TauCeti.symplecticBlockSucc_injective g K (congrArg Subtype.val heq)
    · rintro ⟨A, hA⟩
      have hfix : (A : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) K).mulVec
            (Pi.single (Sum.inl (Fin.last g)) 1) = Pi.single (Sum.inl (Fin.last g)) 1 ∧
          (A : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) K).mulVec
            (Pi.single (Sum.inr (Fin.last g)) 1) = Pi.single (Sum.inr (Fin.last g)) 1 := by
        have hpair := congrArg Subtype.val hA
        exact ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩
      obtain ⟨h, hh⟩ := (TauCeti.exists_symplecticBlockSucc_eq_iff_mulVec_single g K A).mpr hfix
      exact ⟨h, Subtype.ext hh⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

/-- For any fixed nonzero `u`, the linear functional `v ↦ stdSympForm (g + 1) K u v` is
surjective onto `K`, so its fiber over `1` has cardinality `(Fintype.card K) ^ (2 * g + 1)`. -/
private lemma card_fiber_stdSympForm_eq_one [Fintype K] (g : ℕ)
    {u : (Fin (g + 1) ⊕ Fin (g + 1)) → K} (hu : u ≠ 0) :
    Nat.card { v : (Fin (g + 1) ⊕ Fin (g + 1)) → K // stdSympForm (g + 1) K u v = 1 } =
      (Fintype.card K) ^ (2 * g + 1) := by
  classical
  let L : ((Fin (g + 1) ⊕ Fin (g + 1)) → K) →ₗ[K] K :=
    Matrix.toBilin' (Matrix.J (Fin (g + 1)) K) u
  have hL_apply : ∀ v, L v = stdSympForm (g + 1) K u v := fun v ↦ toBilin'_J_apply (g + 1) u v
  -- `L` is nonzero because `toBilin' J` is nondegenerate and `u ≠ 0`.
  have hL_ne : L ≠ 0 := fun h0 ↦
    hu ((Matrix.nondegenerate_toBilin'_J (Fin (g + 1)) K).1 u fun v ↦ by
      have := LinearMap.congr_fun h0 v
      simpa [L] using this)
  -- Hence `L` is surjective onto the 1-dimensional space `K`.
  have hL_surj : Function.Surjective L := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, L v₀ ≠ 0 := by
      by_contra! h
      exact hL_ne (LinearMap.ext h)
    intro c
    refine ⟨(c * (L v₀)⁻¹) • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  obtain ⟨v₁, hv₁⟩ := hL_surj 1
  -- The fiber `{v // L v = 1}` is in bijection with `LinearMap.ker L` via `v ↦ v - v₁`.
  let eFiber : { v // stdSympForm (g + 1) K u v = 1 } ≃ LinearMap.ker L :=
    { toFun := fun v ↦ ⟨v.val - v₁, by
        rw [LinearMap.mem_ker, map_sub, hL_apply, v.property, hv₁, sub_self]⟩
      invFun := fun w ↦ ⟨w.val + v₁, by
        rw [← hL_apply, map_add, LinearMap.mem_ker.mp w.property, hv₁, zero_add]⟩
      left_inv := fun v ↦ Subtype.ext (sub_add_cancel v.val v₁)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.val v₁) }
  rw [Nat.card_congr eFiber]
  -- Compute `Module.finrank K (LinearMap.ker L) = 2 * g + 1` by rank-nullity.
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
  rw [hrange, finrank_top, Module.finrank_self] at hrank
  have hV : Module.finrank K ((Fin (g + 1) ⊕ Fin (g + 1)) → K) = 2 * g + 2 := by
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
    omega
  have hker_dim : Module.finrank K (LinearMap.ker L) = 2 * g + 1 := by omega
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hker_dim]

/-- The number of hyperbolic pairs in `K^{2(g+1)}` is `(q ^ (2 * g + 2) - 1) * q ^ (2 * g + 1)`. -/
private lemma natCard_hypPair [Fintype K] (g : ℕ) :
    Nat.card (HypPair g K) =
      ((Fintype.card K) ^ (2 * g + 2) - 1) * (Fintype.card K) ^ (2 * g + 1) := by
  classical
  -- Any `(u, v)` with `stdSympForm u v = 1` automatically has `u ≠ 0`.
  let e : HypPair g K ≃
      Σ u : { u : (Fin (g + 1) ⊕ Fin (g + 1)) → K // u ≠ 0 },
        { v : (Fin (g + 1) ⊕ Fin (g + 1)) → K // stdSympForm (g + 1) K u.val v = 1 } :=
    { toFun := fun p ↦
        ⟨⟨p.val.1, fun h0 ↦ by
          have hp := p.property
          rw [h0, stdSympForm_def, zero_dotProduct] at hp
          exact zero_ne_one hp⟩, ⟨p.val.2, p.property⟩⟩
      invFun := fun s ↦ ⟨(s.1.val, s.2.val), s.2.property⟩
      left_inv := fun p ↦ rfl
      right_inv := fun s ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ u : { u : (Fin (g + 1) ⊕ Fin (g + 1)) → K // u ≠ 0 },
      Fintype.card { v // stdSympForm (g + 1) K u.val v = 1 } =
        (Fintype.card K) ^ (2 * g + 1) := fun u ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact card_fiber_stdSympForm_eq_one g u.property
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_fin]
  have htwo : g + 1 + (g + 1) = 2 * g + 2 := by omega
  rw [htwo]

/-- **Order of the finite symplectic group**: for any finite field `K` and any `g : ℕ`,
`Nat.card (Matrix.symplecticGroup (Fin g) K) = symplecticGroupOrder (Fintype.card K) g`. -/
theorem natCard_eq [Fintype K] (g : ℕ) :
    Nat.card (Matrix.symplecticGroup (Fin g) K) = symplecticGroupOrder (Fintype.card K) g := by
  classical
  induction g with
  | zero =>
    rw [symplecticGroupOrder_zero]
    let _ : Unique (Matrix.symplecticGroup (Fin 0) K) :=
      { default := 1
        uniq := fun A ↦ Subtype.ext (Matrix.ext fun i _ ↦ isEmptyElim i) }
    exact Nat.card_unique
  | succ g ih =>
    rw [symplecticGroupOrder_succ, ← ih]
    have horbit : MulAction.orbit (Matrix.symplecticGroup (Fin (g + 1)) K) (baseHypPair g K) =
        Set.univ :=
      Set.eq_univ_of_forall fun p ↦ exists_smul_baseHypPair_eq g p
    have hcard_orbit :
        Fintype.card (MulAction.orbit (Matrix.symplecticGroup (Fin (g + 1)) K) (baseHypPair g K)) =
          Nat.card (HypPair g K) := by
      rw [← Nat.card_eq_fintype_card, horbit, Nat.card_coe_set_eq, Set.ncard_univ]
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (Matrix.symplecticGroup (Fin (g + 1)) K) (baseHypPair g K)
    rw [Nat.card_eq_fintype_card, ← hOS, hcard_orbit, ← Nat.card_eq_fintype_card,
      natCard_stabilizer_baseHypPair, natCard_hypPair]

/-- Exact cardinality of `TauCeti.GLSymplecticFin g K` over any finite field `K`:
`Nat.card (TauCeti.GLSymplecticFin g K) = symplecticGroupOrder (Fintype.card K) g`. -/
theorem natCard_GLSymplecticFin [Fintype K] (g : ℕ) :
    Nat.card (TauCeti.GLSymplecticFin g K) = symplecticGroupOrder (Fintype.card K) g := by
  have e₁ := (TauCeti.GLSymplecticFin.mulEquivGLSymplectic (m := g) (R := K)).toEquiv
  have e₂ := (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin g) K).toEquiv
  rw [Nat.card_congr (e₁.trans e₂), natCard_eq]

/-- Specialization of `natCard_eq` to the prime field `ZMod q`:
`Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))` equals
`q ^ (g ^ 2) * ∏ k ∈ Finset.Icc 1 g, (q ^ (2 * k) - 1)`. -/
theorem natCard_zmod_prime (g q : ℕ) [Fact q.Prime] :
    Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)) =
      q ^ (g ^ 2) * ∏ k ∈ Finset.Icc 1 g, (q ^ (2 * k) - 1) := by
  rw [natCard_eq (K := ZMod q), ZMod.card, symplecticGroupOrder_def]

/-- Specialization of `natCard_eq` to the prime field `ZMod q` in terms of
`symplecticGroupOrder q g`. -/
theorem natCard_zmod_prime_eq_order (g q : ℕ) [Fact q.Prime] :
    Nat.card (_root_.Matrix.symplecticGroup (Fin g) (ZMod q)) = symplecticGroupOrder q g := by
  rw [natCard_eq (K := ZMod q), ZMod.card]

/-- At genus `0`, the symplectic group over any commutative ring `R` is trivial of order `1`. -/
@[grind =]
theorem natCard_zero {R : Type*} [CommRing R] :
    Nat.card (Matrix.symplecticGroup (Fin 0) R) = 1 := by
  let _ : Unique (Matrix.symplecticGroup (Fin 0) R) :=
    { default := 1
      uniq := fun A ↦ Subtype.ext (Matrix.ext fun i _ ↦ isEmptyElim i) }
  exact Nat.card_unique

/-- At genus `1`, $\lvert\mathrm{Sp}_2(K)\rvert = q (q^2 - 1)$ where $q = \lvert K \rvert$. -/
theorem natCard_one [Fintype K] :
    Nat.card (Matrix.symplecticGroup (Fin 1) K) =
      Fintype.card K * ((Fintype.card K) ^ 2 - 1) := by
  rw [natCard_eq, symplecticGroupOrder_succ, symplecticGroupOrder_zero]
  ring

/-- At genus `2`, $\lvert\mathrm{Sp}_4(K)\rvert = q^4 (q^2 - 1)(q^4 - 1)$ where
$q = \lvert K \rvert$. -/
theorem natCard_two [Fintype K] :
    Nat.card (Matrix.symplecticGroup (Fin 2) K) =
      (Fintype.card K) ^ 4 * ((Fintype.card K) ^ 2 - 1) * ((Fintype.card K) ^ 4 - 1) := by
  rw [natCard_eq, symplecticGroupOrder_succ, symplecticGroupOrder_succ, symplecticGroupOrder_zero]
  ring

/-- Concrete nontrivial witness: $\lvert\mathrm{Sp}_2(\mathbb{F}_3)\rvert = 24$. -/
theorem natCard_zmod_three_one :
    Nat.card (Matrix.symplecticGroup (Fin 1) (ZMod 3)) = 24 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [natCard_one (K := ZMod 3), ZMod.card]
  rfl

/-- Concrete nontrivial witness: $\lvert\mathrm{Sp}_4(\mathbb{F}_3)\rvert = 51840$. -/
theorem natCard_zmod_three_two :
    Nat.card (Matrix.symplecticGroup (Fin 2) (ZMod 3)) = 51840 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [natCard_two (K := ZMod 3), ZMod.card]
  rfl

end Cardinality

end PaperLib.Matrix.SymplecticGroup
