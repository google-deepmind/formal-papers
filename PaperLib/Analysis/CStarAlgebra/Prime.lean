module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Prime $C^*$-Algebras and Trivial Scalar Center

This module proves that the center of every prime unital complex $C^*$-algebra is trivial (consists
entirely of scalar multiples of the identity), together with concrete prime and non-prime
$C^*$-algebra witnesses.

Specifically:
- `CStarAlgebra.isClosed_center`: the center `Subalgebra.center ℂ A` of any unital complex
  $C^*$-algebra is norm-closed, hence inherits a commutative unital $C^*$-algebra structure as a
  closed $*$-subalgebra.
- `CStarAlgebra.center_eq_bot_of_isPrimeRing`: if `A` is a unital complex $C^*$-algebra that is a
  prime ring (`IsPrimeRing A`), then `Subalgebra.center ℂ A = ⊥` (every central element is a scalar
  multiple of `1`, proved via Gelfand duality and Urysohn's lemma on the character space of the
  center).
- Witnesses: `CStarMatrix (Fin 2) (Fin 2) ℂ` is a prime unital $C^*$-algebra with center `⊥`,
  whereas `ℂ × ℂ` is a nontrivial unital $C^*$-algebra whose center strictly contains `⊥`,
  witnessing `¬ IsPrimeRing (ℂ × ℂ)`.

## Main declarations

- `CStarAlgebra.isClosed_center`
- `CStarAlgebra.center_eq_bot_of_isPrimeRing`
- `CStarAlgebra.mem_bot_of_mem_center_of_isPrimeRing`
- `CStarAlgebra.exists_algebraMap_eq_of_mem_center_of_isPrimeRing`
- `CStarAlgebra.mem_center_iff_exists_algebraMap_of_isPrimeRing`
- `CStarAlgebra.isPrimeRing_cstarMatrix`
- `CStarAlgebra.isPrimeRing_cstarMatrix_fin_two`
- `CStarAlgebra.center_cstarMatrix_fin_two_eq_bot`
- `CStarAlgebra.center_cstarMatrix_fin_two_ne_top`
- `CStarAlgebra.center_complex_prod_ne_bot`
- `CStarAlgebra.not_isPrimeRing_complex_prod`

## References

* Yongqi Fan, Xiaofei Qi, Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of
  Triple Products on $C^*$-Algebras*, arXiv:2607.12623 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open WeakDual
open scoped ComplexOrder

namespace CStarAlgebra

section Center

/-- The center `Subalgebra.center ℂ A` of any unital complex $C^*$-algebra `A` is norm-closed. -/
theorem isClosed_center (A : Type*) [CStarAlgebra A] :
    IsClosed (Subalgebra.center ℂ A : Set A) := by
  rw [← Subalgebra.centralizer_univ, Subalgebra.coe_centralizer]
  exact Set.isClosed_centralizer Set.univ

private def centerStarSubalgebra (A : Type*) [CStarAlgebra A] : StarSubalgebra ℂ A where
  toSubalgebra := Subalgebra.center ℂ A
  star_mem' := Set.star_mem_center

private instance isClosed_centerStarSubalgebra (A : Type*) [CStarAlgebra A] :
    IsClosed (centerStarSubalgebra A : Set A) :=
  isClosed_center A

private instance isMulCommutative_centerStarSubalgebra (A : Type*) [CStarAlgebra A] :
    IsMulCommutative (centerStarSubalgebra A) :=
  ⟨⟨fun x y ↦ Subtype.ext (Subalgebra.mem_center_iff.mp y.property x.val)⟩⟩

section CenterGelfand

open scoped IsMulCommutative

private lemma subsingleton_characterSpace_centerStarSubalgebra {A : Type*} [CStarAlgebra A]
    [IsPrimeRing A] :
    Subsingleton (characterSpace ℂ (centerStarSubalgebra A)) := by
  let Z := centerStarSubalgebra A
  refine ⟨fun χ₁ χ₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hχ₁, hχ₂, hdisj⟩ := t2_separation hne
  obtain ⟨φ₁, hφ₁_zero, hφ₁_one, -⟩ := exists_continuous_zero_one_of_isClosed
    hU₁.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr hχ₁))
  obtain ⟨φ₂, hφ₂_zero, hφ₂_one, -⟩ := exists_continuous_zero_one_of_isClosed
    hU₂.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr hχ₂))
  let f₁ : C(characterSpace ℂ Z, ℂ) :=
    ⟨fun χ ↦ (φ₁ χ : ℂ), Complex.continuous_ofReal.comp φ₁.continuous⟩
  let f₂ : C(characterSpace ℂ Z, ℂ) :=
    ⟨fun χ ↦ (φ₂ χ : ℂ), Complex.continuous_ofReal.comp φ₂.continuous⟩
  have hf₁χ₁ : f₁ χ₁ = 1 := by
    change (φ₁ χ₁ : ℂ) = 1
    rw [hφ₁_one (Set.mem_singleton χ₁), Pi.one_apply, Complex.ofReal_one]
  have hf₂χ₂ : f₂ χ₂ = 1 := by
    change (φ₂ χ₂ : ℂ) = 1
    rw [hφ₂_one (Set.mem_singleton χ₂), Pi.one_apply, Complex.ofReal_one]
  have hf₁₂ : f₁ * f₂ = 0 := by
    ext χ
    change (φ₁ χ : ℂ) * (φ₂ χ : ℂ) = 0
    by_cases hmem : χ ∈ U₁
    · have hnot : χ ∉ U₂ := Set.disjoint_left.mp hdisj hmem
      have h0 : φ₂ χ = 0 := hφ₂_zero hnot
      rw [h0, Complex.ofReal_zero, mul_zero]
    · have h0 : φ₁ χ = 0 := hφ₁_zero hmem
      rw [h0, Complex.ofReal_zero, zero_mul]
  let z₁ : Z := (gelfandStarTransform Z).symm f₁
  let z₂ : Z := (gelfandStarTransform Z).symm f₂
  have hz₁_ne : (z₁ : A) ≠ 0 := by
    intro h0
    have hz₁0 : z₁ = 0 := Subtype.ext h0
    have hval : (gelfandStarTransform Z z₁) χ₁ = 0 := by rw [hz₁0, map_zero]; rfl
    rw [(gelfandStarTransform Z).apply_symm_apply f₁, hf₁χ₁] at hval
    exact one_ne_zero hval
  have hz₂_ne : (z₂ : A) ≠ 0 := by
    intro h0
    have hz₂0 : z₂ = 0 := Subtype.ext h0
    have hval : (gelfandStarTransform Z z₂) χ₂ = 0 := by rw [hz₂0, map_zero]; rfl
    rw [(gelfandStarTransform Z).apply_symm_apply f₂, hf₂χ₂] at hval
    exact one_ne_zero hval
  have hz₁₂ : (z₁ : A) * (z₂ : A) = 0 := by
    have hmul : z₁ * z₂ = 0 := by
      dsimp only [z₁, z₂]
      rw [← map_mul, hf₁₂, map_zero]
    exact congrArg Subtype.val hmul
  have hprime := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsPrimeRing A›).2
  rcases hprime (z₁ : A) (z₂ : A) (fun r ↦ by
    have hcomm : r * (z₂ : A) = (z₂ : A) * r := Subalgebra.mem_center_iff.mp z₂.property r
    rw [mul_assoc, hcomm, ← mul_assoc, hz₁₂, zero_mul]) with h1 | h2
  · exact hz₁_ne h1
  · exact hz₂_ne h2

/-- **Trivial center of prime unital $C^*$-algebras**: the center `Subalgebra.center ℂ A` of any
prime unital complex $C^*$-algebra `A` equals `⊥ = ℂ · 1`. -/
theorem center_eq_bot_of_isPrimeRing {A : Type*} [CStarAlgebra A] [IsPrimeRing A] :
    Subalgebra.center ℂ A = ⊥ := by
  let Z := centerStarSubalgebra A
  have hZ_nt : Nontrivial Z :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  have hZ_sub : Subsingleton (characterSpace ℂ Z) :=
    subsingleton_characterSpace_centerStarSubalgebra
  obtain ⟨χ₀⟩ := (inferInstance : Nonempty (characterSpace ℂ Z))
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  let zZ : Z := ⟨z, hz⟩
  let c : ℂ := χ₀ zZ
  have hgt : gelfandStarTransform Z zZ = gelfandStarTransform Z (algebraMap ℂ Z c) := by
    ext χ
    rw [Subsingleton.elim χ χ₀]
    change χ₀ zZ = χ₀ (algebraMap ℂ Z c)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one]
  have hz_eq : zZ = algebraMap ℂ Z c := (gelfandStarTransform Z).injective hgt
  exact Algebra.mem_bot.mpr ⟨c, (congrArg Subtype.val hz_eq).symm⟩

end CenterGelfand

/-- Every element of the center of a prime unital complex $C^*$-algebra `A` lies in `⊥`. -/
theorem mem_bot_of_mem_center_of_isPrimeRing {A : Type*} [CStarAlgebra A] [IsPrimeRing A]
    {z : A} (hz : z ∈ Subalgebra.center ℂ A) : z ∈ (⊥ : Subalgebra ℂ A) := by
  rw [← center_eq_bot_of_isPrimeRing]
  exact hz

/-- Every central element of a prime unital complex $C^*$-algebra `A` is a complex scalar multiple
of `1`. -/
theorem exists_algebraMap_eq_of_mem_center_of_isPrimeRing {A : Type*} [CStarAlgebra A]
    [IsPrimeRing A] {z : A} (hz : z ∈ Subalgebra.center ℂ A) :
    ∃ c : ℂ, algebraMap ℂ A c = z :=
  Algebra.mem_bot.mp (mem_bot_of_mem_center_of_isPrimeRing hz)

/-- In a prime unital complex $C^*$-algebra `A`, an element is central if and only if it is a
complex scalar multiple of `1`. -/
theorem mem_center_iff_exists_algebraMap_of_isPrimeRing {A : Type*} [CStarAlgebra A]
    [IsPrimeRing A] {z : A} :
    z ∈ Subalgebra.center ℂ A ↔ ∃ c : ℂ, algebraMap ℂ A c = z :=
  ⟨exists_algebraMap_eq_of_mem_center_of_isPrimeRing,
    fun ⟨c, hc⟩ ↦ hc ▸ Subalgebra.algebraMap_mem (Subalgebra.center ℂ A) c⟩

end Center

section Witnesses

/-- For a nonempty finite index type `n`, the matrix ring `CStarMatrix n n R` over a prime ring
`R` is a prime ring. -/
theorem isPrimeRing_cstarMatrix {R : Type*} [Ring R] [IsPrimeRing R]
    (n : Type*) [Fintype n] [Nonempty n] :
    IsPrimeRing (CStarMatrix n n R) := by
  classical
  let e : Matrix n n R ≃+* CStarMatrix n n R := CStarMatrix.ofMatrixRingEquiv
  have hM : IsPrimeRing (Matrix n n R) := matrix_isPrimeRing_iff.mpr inferInstance
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hM ⊢
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  rcases hM.2 (e.symm a) (e.symm b) (fun r ↦ e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, hab (e r), map_zero]))
    with ha | hb
  · exact Or.inl (e.symm.injective (ha.trans (map_zero e.symm).symm))
  · exact Or.inr (e.symm.injective (hb.trans (map_zero e.symm).symm))

/-- The $2 \times 2$ complex matrix $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` is a prime
ring. -/
theorem isPrimeRing_cstarMatrix_fin_two : IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  isPrimeRing_cstarMatrix (Fin 2)

/-- Witness on a noncommutative prime $C^*$-algebra: the center of `CStarMatrix (Fin 2) (Fin 2) ℂ`
equals `⊥`. -/
theorem center_cstarMatrix_fin_two_eq_bot :
    Subalgebra.center ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) = ⊥ :=
  have : IsPrimeRing (CStarMatrix (Fin 2) (Fin 2) ℂ) := isPrimeRing_cstarMatrix_fin_two
  center_eq_bot_of_isPrimeRing

/-- The prime $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` is noncommutative (`center ≠ ⊤`). -/
theorem center_cstarMatrix_fin_two_ne_top :
    Subalgebra.center ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ ⊤ := by
  intro htop
  let e₀₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
  let e₀₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  have he₀₁ : e₀₁ ∈ Subalgebra.center ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := htop ▸ trivial
  have hcomm := Subalgebra.mem_center_iff.mp he₀₁ e₀₀
  have h01 : (e₀₀ * e₀₁) 0 1 = (e₀₁ * e₀₀) 0 1 := congrArg (fun M ↦ M 0 1) hcomm
  simp only [CStarMatrix.mul_apply, Fin.sum_univ_two, e₀₀, e₀₁, CStarMatrix.ofMatrix_apply,
    Matrix.single_apply] at h01
  norm_num at h01

/-- Sharpness witness: the center of the nontrivial commutative unital $C^*$-algebra `ℂ × ℂ`
strictly contains `⊥` because `(1, 0) ∈ Subalgebra.center ℂ (ℂ × ℂ)` while `(1, 0) ∉ ⊥`. -/
theorem center_complex_prod_ne_bot : Subalgebra.center ℂ (ℂ × ℂ) ≠ ⊥ := by
  intro hbot
  have hmem : ((1 : ℂ), (0 : ℂ)) ∈ Subalgebra.center ℂ (ℂ × ℂ) :=
    Subalgebra.mem_center_iff.mpr fun ⟨a, b⟩ ↦ Prod.ext (mul_comm a 1) (mul_comm b 0)
  rw [hbot, Algebra.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 : c = 1 := by simpa using congrArg Prod.fst hc
  have h0 : c = 0 := by simpa using congrArg Prod.snd hc
  exact one_ne_zero (h1.symm.trans h0)

/-- Sharpness witness: `ℂ × ℂ` is a nontrivial unital $C^*$-algebra that is not a prime ring. -/
theorem not_isPrimeRing_complex_prod : ¬ IsPrimeRing (ℂ × ℂ) := fun h ↦
  center_complex_prod_ne_bot (@center_eq_bot_of_isPrimeRing (ℂ × ℂ) _ h)

end Witnesses

end CStarAlgebra
