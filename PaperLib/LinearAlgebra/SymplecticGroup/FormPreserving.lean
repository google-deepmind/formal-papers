module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.GeneralLinearGroup.RelativeElementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Bilinear Form-Preserving Subgroups, Congruence Subgroups, and the Symplectic Bridge

Over a commutative ring `R`, any square matrix `φ : Matrix ι ι R` defines the bilinear
form-preserving subgroup `Matrix.GeneralLinearGroup.formPreservingSubgroup φ ≤ GL ι R` of
matrices `g` satisfying `gᵀ * φ * g = φ`, and its principal level-`I` congruence subgroup
`Matrix.GeneralLinearGroup.formCongruenceSubgroup φ I`, which is normal in
`formPreservingSubgroup φ` and invariant under matrix congruence `φ ↦ hᵀ * φ * h` via
conjugation in `GL ι R`. Specializing to `Matrix.symplecticBlockDiag m R` yields
`Matrix.GeneralLinearGroup.stdSymplecticSubgroup m R`, identified with `TauCeti.GLSymplecticFin m R`
via `Matrix.symplecticInterleaveEquiv m`, giving determinant `1` and concrete `ℤ` / `ℚ` witnesses.

## Main declarations

* `Matrix.GeneralLinearGroup.formPreservingSubgroup`, `formCongruenceSubgroup`, and their API
  (`mem_formPreservingSubgroup_iff`, `formPreservingSubgroup_mul_transpose`,
  `formPreservingSubgroupMapHom`, `mem_formCongruenceSubgroup_iff`, `_top`, `_bot`, `_mono`,
  `formCongruenceSubgroup_normal`, and congruence conjugation invariance).
* `Matrix.symplecticInterleaveEquiv`, `Matrix.reindex_symplecticInterleaveEquiv_J`,
  `Matrix.symplecticBlockDiag_mul_self`, `Matrix.GeneralLinearGroup.stdSymplecticSubgroup`,
  `stdSymplecticEquivGLSymplecticFin`, `mem_stdSymplecticSubgroup_det_eq_one`,
  `mem_formPreservingSubgroup_det_eq_one_of_congr`, and integral/rational witnesses.

## References

* Ruddarraju Amrutha, Pratyusha Chattopadhyay, *Equality of elementary symplectic group and
  symplectic group*, arXiv:2412.10696 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ## 1. Bilinear form-preserving and congruence subgroups -/

namespace Matrix.GeneralLinearGroup

section FormPreserving

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **bilinear form-preserving subgroup** of `GL ι R` attached to `φ : Matrix ι ι R`,
consisting of all invertible matrices `g` satisfying `gᵀ * φ * g = φ`. -/
def formPreservingSubgroup (φ : Matrix ι ι R) : Subgroup (GL ι R) where
  carrier := {g : GL ι R | (g : Matrix ι ι R)ᵀ * φ * (g : Matrix ι ι R) = φ}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, transpose_mul] at ha hb ⊢
    calc (b : Matrix ι ι R)ᵀ * (a : Matrix ι ι R)ᵀ * φ *
          ((a : Matrix ι ι R) * (b : Matrix ι ι R))
        = (b : Matrix ι ι R)ᵀ * ((a : Matrix ι ι R)ᵀ * φ * (a : Matrix ι ι R)) *
            (b : Matrix ι ι R) := by simp only [Matrix.mul_assoc]
      _ = φ := by rw [ha, hb]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    let G : Matrix ι ι R := g; let Ginv : Matrix ι ι R := ↑g⁻¹
    have hL : Ginvᵀ * Gᵀ = 1 := by
      rw [← Matrix.transpose_mul, show G * Ginv = 1 from g.mul_inv, Matrix.transpose_one]
    calc Ginvᵀ * φ * Ginv = Ginvᵀ * (Gᵀ * φ * G) * Ginv := by rw [hg]
      _ = (Ginvᵀ * Gᵀ) * φ * (G * Ginv) := by simp only [Matrix.mul_assoc]
      _ = φ := by rw [hL, show G * Ginv = 1 from g.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Definitional carrier characterization of `formPreservingSubgroup`. -/
theorem formPreservingSubgroup_def (φ : Matrix ι ι R) :
    (formPreservingSubgroup φ : Set (GL ι R)) =
      {g : GL ι R | (g : Matrix ι ι R)ᵀ * φ * (g : Matrix ι ι R) = φ} := by rfl

/-- Membership in `formPreservingSubgroup φ` is `gᵀ * φ * g = φ`. -/
@[simp, grind =]
theorem mem_formPreservingSubgroup_iff {φ : Matrix ι ι R} {g : GL ι R} :
    g ∈ formPreservingSubgroup φ ↔ (g : Matrix ι ι R)ᵀ * φ * (g : Matrix ι ι R) = φ :=
  Iff.rfl

/-- If `φ` has unit determinant and `g ∈ formPreservingSubgroup φ`, then `g * φ⁻¹ * gᵀ = φ⁻¹`. -/
theorem formPreservingSubgroup_mul_transpose {φ : Matrix ι ι R} (hφ : IsUnit φ.det)
    {g : GL ι R} (hg : g ∈ formPreservingSubgroup φ) :
    (g : Matrix ι ι R) * φ⁻¹ * (g : Matrix ι ι R)ᵀ = φ⁻¹ := by
  let G : Matrix ι ι R := g; let Ginv : Matrix ι ι R := ↑g⁻¹
  have hg' : Gᵀ * φ * G = φ := mem_formPreservingSubgroup_iff.mp hg
  have hmul : G * φ⁻¹ * Gᵀ * φ = 1 := by
    calc G * φ⁻¹ * Gᵀ * φ
        = G * φ⁻¹ * Gᵀ * φ * (G * Ginv) := by
            rw [show G * Ginv = 1 from g.mul_inv, Matrix.mul_one]
      _ = G * (φ⁻¹ * (Gᵀ * φ * G)) * Ginv := by simp only [Matrix.mul_assoc]
      _ = G * (φ⁻¹ * φ) * Ginv := by rw [hg']
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hφ, Matrix.mul_one, show G * Ginv = 1 from g.mul_inv]
  calc G * φ⁻¹ * Gᵀ
      = (G * φ⁻¹ * Gᵀ) * (φ * φ⁻¹) := by rw [Matrix.mul_nonsing_inv _ hφ, Matrix.mul_one]
    _ = (G * φ⁻¹ * Gᵀ * φ) * φ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = φ⁻¹ := by rw [hmul, Matrix.one_mul]

/-- A ring homomorphism `f : R →+* S` carries `formPreservingSubgroup φ` into
`formPreservingSubgroup (φ.map f)`. -/
theorem formPreservingSubgroup_map_mem {S : Type*} [CommRing S] (f : R →+* S)
    {φ : Matrix ι ι R} {g : GL ι R} (hg : g ∈ formPreservingSubgroup φ) :
    Matrix.GeneralLinearGroup.map f g ∈ formPreservingSubgroup (φ.map f) := by
  rw [mem_formPreservingSubgroup_iff] at hg ⊢
  simpa only [GeneralLinearGroup.val_map_apply, ← Matrix.transpose_map, ← Matrix.map_mul] using
    congrArg (Matrix.map · f) hg

/-- Group homomorphism between form-preserving subgroups induced by `f : R →+* S`. -/
def formPreservingSubgroupMapHom {S : Type*} [CommRing S] (φ : Matrix ι ι R) (f : R →+* S) :
    formPreservingSubgroup φ →* formPreservingSubgroup (φ.map f) where
  toFun g := ⟨Matrix.GeneralLinearGroup.map f
      (g : GL ι R), formPreservingSubgroup_map_mem f g.property⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map (n := ι) f))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map (n := ι) f) a.val b.val)

/-- Coercing `formPreservingSubgroupMapHom φ f g` to `GL ι S` gives `map f g`. -/
@[simp, grind =]
theorem coe_formPreservingSubgroupMapHom {S : Type*} [CommRing S]
    (φ : Matrix ι ι R) (f : R →+* S) (g : formPreservingSubgroup φ) :
    ((formPreservingSubgroupMapHom φ f g : formPreservingSubgroup (φ.map f)) : GL ι S) =
      Matrix.GeneralLinearGroup.map f (g : GL ι R) := by rfl

/-- The **principal congruence subgroup** of `formPreservingSubgroup φ` of level `I : Ideal R`. -/
def formCongruenceSubgroup (φ : Matrix ι ι R) (I : Ideal R) : Subgroup (GL ι R) :=
  ((formPreservingSubgroupMapHom φ (Ideal.Quotient.mk I)).ker).map
    (formPreservingSubgroup φ).subtype

/-- Definitional unfolding of `formCongruenceSubgroup`. -/
theorem formCongruenceSubgroup_def (φ : Matrix ι ι R) (I : Ideal R) :
    formCongruenceSubgroup φ I =
      ((formPreservingSubgroupMapHom φ (Ideal.Quotient.mk I)).ker).map
        (formPreservingSubgroup φ).subtype := by rfl

/-- Every element of `formCongruenceSubgroup φ I` preserves `φ`. -/
theorem formCongruenceSubgroup_le_formPreservingSubgroup (φ : Matrix ι ι R) (I : Ideal R) :
    formCongruenceSubgroup φ I ≤ formPreservingSubgroup φ := Subgroup.map_subtype_le _

/-- Membership in `formCongruenceSubgroup φ I` iff `g` preserves `φ` and reduces to `1` mod `I`. -/
@[simp]
theorem mem_formCongruenceSubgroup_iff {φ : Matrix ι ι R} {I : Ideal R} {g : GL ι R} :
    g ∈ formCongruenceSubgroup φ I ↔
      g ∈ formPreservingSubgroup φ ∧ Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  rw [formCongruenceSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_formPreservingSubgroupMapHom] at hx; exact
        ⟨x.property, hx⟩
  · rintro ⟨hg, hmap⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_formPreservingSubgroupMapHom]; exact hmap

/-- For the unit ideal `⊤`, `formCongruenceSubgroup φ ⊤ = formPreservingSubgroup φ`. -/
@[simp]
theorem formCongruenceSubgroup_top (φ : Matrix ι ι R) :
    formCongruenceSubgroup φ (⊤ : Ideal R) = formPreservingSubgroup φ := by
  ext g; rw [mem_formCongruenceSubgroup_iff]
  have hsub : Subsingleton (R ⧸ (⊤ : Ideal R)) :=
    subsingleton_of_zero_eq_one (Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top).symm
  have h1 : Matrix.GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (⊤ : Ideal R)) g = 1 :=
    Units.ext <| Matrix.ext fun _ _ ↦ Subsingleton.elim _ _
  simp [h1]

/-- For the zero ideal `⊥`, `formCongruenceSubgroup φ ⊥ = ⊥`. -/
@[simp]
theorem formCongruenceSubgroup_bot (φ : Matrix ι ι R) :
    formCongruenceSubgroup φ (⊥ : Ideal R) = ⊥ := by
  ext g; rw [mem_formCongruenceSubgroup_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨_, hmap⟩
    have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal R)) := fun a b hab ↦ by
      rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at hab; exact hab
    exact Matrix.GeneralLinearGroup.map_injective hinj (hmap.trans (map_one _).symm)
  · rintro rfl; exact ⟨one_mem _, map_one _⟩

/-- Monotonicity of `formCongruenceSubgroup` in the ideal `I`. -/
@[gcongr]
theorem formCongruenceSubgroup_mono (φ : Matrix ι ι R) {I J : Ideal R} (hIJ : I ≤ J) :
    formCongruenceSubgroup φ I ≤ formCongruenceSubgroup φ J := by
  intro g hg; rw [mem_formCongruenceSubgroup_iff] at hg ⊢; refine ⟨hg.1, ?_⟩
  ext i j
  have hij := congrArg (fun x : GL ι (R ⧸ I) ↦ x i j) hg.2
  simp only [GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply] at hij ⊢
  by_cases h : i = j
  · simp only [h, ↓reduceIte] at hij ⊢
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hij
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]; exact hIJ hij
  · simp only [h, ↓reduceIte] at hij ⊢
    rw [Ideal.Quotient.eq_zero_iff_mem] at hij ⊢; exact hIJ hij

/-- `formCongruenceSubgroup φ I` is normal inside `formPreservingSubgroup φ`. -/
instance formCongruenceSubgroup_normal (φ : Matrix ι ι R) (I : Ideal R) :
    ((formCongruenceSubgroup φ I).subgroupOf (formPreservingSubgroup φ)).Normal where
  conj_mem x hx g := by
    rw [Subgroup.mem_subgroupOf, mem_formCongruenceSubgroup_iff] at hx ⊢
    refine ⟨(formPreservingSubgroup φ).mul_mem ((formPreservingSubgroup φ).mul_mem g.property hx.1)
      ((formPreservingSubgroup φ).inv_mem g.property), ?_⟩
    simp [map_mul, hx.2]

/-- Congruence conjugation invariance: if `φ = hᵀ * φ' * h` with `h : GL ι R`, then
`g ∈ formPreservingSubgroup φ ↔ h * g * h⁻¹ ∈ formPreservingSubgroup φ'`. -/
theorem mem_formPreservingSubgroup_iff_conj {φ φ' : Matrix ι ι R} {h : GL ι R}
    (hφ : φ = (h : Matrix ι ι R)ᵀ * φ' * (h : Matrix ι ι R)) (g : GL ι R) :
    g ∈ formPreservingSubgroup φ ↔ h * g * h⁻¹ ∈ formPreservingSubgroup φ' := by
  rw [mem_formPreservingSubgroup_iff, mem_formPreservingSubgroup_iff]
  let H : Matrix ι ι R := h; let Hinv : Matrix ι ι R := ↑h⁻¹; let G : Matrix ι ι R := g
  have hH : Hinv * H = 1 := h.inv_mul; have hH' : H * Hinv = 1 := h.mul_inv
  have hHt : Hinvᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, hH', Matrix.transpose_one]
  have hHt' : Hᵀ * Hinvᵀ = 1 := by rw [← Matrix.transpose_mul, hH, Matrix.transpose_one]
  have hlhs : (↑(h * g * h⁻¹) : Matrix ι ι R) = H * G * Hinv := rfl
  have hg_eq : (g : Matrix ι ι R) = G := rfl
  rw [hlhs, hg_eq, Matrix.transpose_mul, Matrix.transpose_mul]
  constructor
  · intro hg
    calc Hinvᵀ * (Gᵀ * Hᵀ) * φ' * (H * G * Hinv)
        = Hinvᵀ * ((Gᵀ * (Hᵀ * φ' * H)) * G) * Hinv := by simp only [Matrix.mul_assoc]
      _ = Hinvᵀ * (Gᵀ * φ * G) * Hinv := by rw [← hφ]
      _ = (Hinvᵀ * Hᵀ) * φ' * (H * Hinv) := by rw [hg, hφ]; simp only [H, Matrix.mul_assoc]
      _ = φ' := by rw [hHt, hH', Matrix.one_mul, Matrix.mul_one]
  · intro hg
    calc Gᵀ * φ * G
        = (Hᵀ * Hinvᵀ) * (Gᵀ * (Hᵀ * φ' * H) * G) * (Hinv * H) := by
          rw [hHt', hH, ← hφ, Matrix.one_mul, Matrix.mul_one]
      _ = Hᵀ * (Hinvᵀ * (Gᵀ * Hᵀ) * φ' * (H * G * Hinv)) * H := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * φ' * H := by rw [hg]
      _ = φ := hφ.symm

/-- Pullback form of congruence conjugation invariance for `formPreservingSubgroup`. -/
theorem formPreservingSubgroup_eq_comap_conj {φ φ' : Matrix ι ι R} {h : GL ι R}
    (hφ : φ = (h : Matrix ι ι R)ᵀ * φ' * (h : Matrix ι ι R)) :
    formPreservingSubgroup φ = (formPreservingSubgroup φ').comap (MulAut.conj h).toMonoidHom := by
  ext g; simpa [Subgroup.mem_comap] using mem_formPreservingSubgroup_iff_conj hφ g

/-- Congruence conjugation invariance for principal congruence subgroups: under `φ = hᵀ * φ' * h`,
`g ∈ formCongruenceSubgroup φ I ↔ h * g * h⁻¹ ∈ formCongruenceSubgroup φ' I`. -/
theorem mem_formCongruenceSubgroup_iff_conj {φ φ' : Matrix ι ι R} {h : GL ι R}
    (hφ : φ = (h : Matrix ι ι R)ᵀ * φ' * (h : Matrix ι ι R)) (I : Ideal R) (g : GL ι R) :
    g ∈ formCongruenceSubgroup φ I ↔ h * g * h⁻¹ ∈ formCongruenceSubgroup φ' I := by
  rw [mem_formCongruenceSubgroup_iff, mem_formCongruenceSubgroup_iff,
    mem_formPreservingSubgroup_iff_conj hφ]
  refine and_congr_right fun _ ↦ ?_; simp only [map_mul, map_inv]
  constructor
  · intro hg; rw [hg, mul_one, mul_inv_cancel]
  · intro hconj
    let mh := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) h
    simpa [mh, mul_assoc] using congrArg (fun x ↦ mh⁻¹ * x * mh) hconj

/-- Pullback form of congruence conjugation invariance for `formCongruenceSubgroup`. -/
theorem formCongruenceSubgroup_eq_comap_conj {φ φ' : Matrix ι ι R} {h : GL ι R}
    (hφ : φ = (h : Matrix ι ι R)ᵀ * φ' * (h : Matrix ι ι R)) (I : Ideal R) :
    formCongruenceSubgroup φ I =
      (formCongruenceSubgroup φ' I).comap (MulAut.conj h).toMonoidHom := by
  ext g; simpa [Subgroup.mem_comap] using mem_formCongruenceSubgroup_iff_conj hφ I g

end FormPreserving

end Matrix.GeneralLinearGroup

/-! ## 2. Block-diagonal standard symplectic group and `TauCeti.GLSymplecticFin` bridge -/

namespace Matrix

/-- The canonical bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` interleaving the two summands into
adjacent symplectic pairs: `Sum.inr r ↦ 2 * r` and `Sum.inl r ↦ 2 * r + 1`. -/
def symplecticInterleaveEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun r ↦ ⟨2 * (r : ℕ) + 1, by omega⟩) (fun r ↦ ⟨2 * (r : ℕ), by omega⟩)
  invFun i :=
    if (i : ℕ) % 2 = 0 then Sum.inr ⟨(i : ℕ) / 2, by omega⟩
    else Sum.inl ⟨(i : ℕ) / 2, by omega⟩
  left_inv x := by
    rcases x with r | r <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp only [show (2 * (r : ℕ) + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · simp only [show (2 * (r : ℕ)) % 2 = 0 by omega, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv i := by
    by_cases h : (i : ℕ) % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inr, Fin.ext_iff]; omega
    · simp only [h, ↓reduceIte, Sum.elim_inl, Fin.ext_iff]; omega

/-- Action of `Matrix.symplecticInterleaveEquiv m` on `Sum.inl r`. -/
@[simp] theorem symplecticInterleaveEquiv_inl (m : ℕ) (r : Fin m) :
    symplecticInterleaveEquiv m (Sum.inl r) = ⟨2 * (r : ℕ) + 1, by omega⟩ := by rfl

/-- Action of `Matrix.symplecticInterleaveEquiv m` on `Sum.inr r`. -/
@[simp] theorem symplecticInterleaveEquiv_inr (m : ℕ) (r : Fin m) :
    symplecticInterleaveEquiv m (Sum.inr r) = ⟨2 * (r : ℕ), by omega⟩ := by rfl

/-- Explicit inverse formula for `Matrix.symplecticInterleaveEquiv m`. -/
theorem symplecticInterleaveEquiv_symm_apply (m : ℕ) (i : Fin (2 * m)) :
    (symplecticInterleaveEquiv m).symm i =
      if (i : ℕ) % 2 = 0 then Sum.inr ⟨(i : ℕ) / 2, by omega⟩
      else Sum.inl ⟨(i : ℕ) / 2, by omega⟩ := by rfl

/-- Reindexing `Matrix.J (Fin m) R` along `Matrix.symplecticInterleaveEquiv m` yields
`Matrix.symplecticBlockDiag m R`. -/
theorem reindex_symplecticInterleaveEquiv_J (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.reindex (symplecticInterleaveEquiv m) (symplecticInterleaveEquiv m)
        (Matrix.J (Fin m) R) =
      Matrix.symplecticBlockDiag m R := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, symplecticBlockDiag_apply,
    symplecticInterleaveEquiv_symm_apply, symplecticInterleaveEquiv_symm_apply]
  by_cases hi : (i : ℕ) % 2 = 0 <;> by_cases hj : (j : ℕ) % 2 = 0 <;>
    by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2 <;>
    simp [hi, hj, hdiv, Matrix.J, show (i : ℕ) % 2 = 1 ↔ (i : ℕ) % 2 ≠ 0 by omega,
      show (j : ℕ) % 2 = 1 ↔ (j : ℕ) % 2 ≠ 0 by omega]

/-- `Matrix.symplecticBlockDiag m R` squares to `-1`. -/
theorem symplecticBlockDiag_mul_self (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.symplecticBlockDiag m R * Matrix.symplecticBlockDiag m R = -1 := by
  rw [← reindex_symplecticInterleaveEquiv_J]
  have hmul := (Matrix.reindexRingEquiv R (symplecticInterleaveEquiv m)).map_mul
    (Matrix.J (Fin m) R) (Matrix.J (Fin m) R)
  change Matrix.reindex (symplecticInterleaveEquiv m) (symplecticInterleaveEquiv m)
      (Matrix.J (Fin m) R * Matrix.J (Fin m) R) =
    Matrix.reindex (symplecticInterleaveEquiv m) (symplecticInterleaveEquiv m)
      (Matrix.J (Fin m) R) *
    Matrix.reindex (symplecticInterleaveEquiv m) (symplecticInterleaveEquiv m)
      (Matrix.J (Fin m) R) at hmul
  rw [← hmul, Matrix.J_squared]
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]

end Matrix

namespace Matrix.GeneralLinearGroup

section StdSymplectic

/-- The **standard block-diagonal symplectic group** of rank `2 * m` over `R`: the subgroup of
`GL (Fin (2 * m)) R` preserving `Matrix.symplecticBlockDiag m R`. -/
def stdSymplecticSubgroup (m : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin (2 * m)) R) :=
  formPreservingSubgroup (Matrix.symplecticBlockDiag m R)

/-- Definitional unfolding of `stdSymplecticSubgroup`. -/
theorem stdSymplecticSubgroup_def (m : ℕ) (R : Type*) [CommRing R] :
    stdSymplecticSubgroup m R = formPreservingSubgroup (Matrix.symplecticBlockDiag m R) := by rfl

/-- Membership in `stdSymplecticSubgroup m R` is
`gᵀ * Matrix.symplecticBlockDiag m R * g = Matrix.symplecticBlockDiag m R`. -/
@[simp, grind =]
theorem mem_stdSymplecticSubgroup_iff {m : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin (2 * m)) R} :
    g ∈ stdSymplecticSubgroup m R ↔
      (g : Matrix (Fin (2 * m)) (Fin (2 * m)) R)ᵀ * Matrix.symplecticBlockDiag m R *
        (g : Matrix (Fin (2 * m)) (Fin (2 * m)) R) = Matrix.symplecticBlockDiag m R :=
  Iff.rfl

private theorem submatrix_symplecticBlockDiag_eq_JFin (m : ℕ) (R : Type*) [CommRing R] :
    (Matrix.symplecticBlockDiag m R).submatrix
        ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm
        ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm =
      TauCeti.JFin m R := by
  rw [← Matrix.reindex_symplecticInterleaveEquiv_J, TauCeti.JFin_eq_submatrix]
  ext i j; simp [Matrix.reindex_apply]

private theorem mem_stdSymplecticSubgroup_iff_reindexGL (m : ℕ) (R : Type*) [CommRing R]
    (g : GL (Fin (2 * m)) R) :
    g ∈ stdSymplecticSubgroup m R ↔
      Equiv.reindexGL ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv) R g ∈
        TauCeti.GLSymplecticFin m R := by
  let e := (Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv
  rw [mem_stdSymplecticSubgroup_iff, TauCeti.GLSymplecticFin.mem_iff', Equiv.coe_reindexGL]
  have hJ : (Matrix.symplecticBlockDiag m R).submatrix e.symm e.symm = TauCeti.JFin m R :=
    submatrix_symplecticBlockDiag_eq_JFin m R
  have heq : ((g : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix e.symm e.symm)ᵀ *
        TauCeti.JFin m R * ((g : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix e.symm e.symm) =
      ((g : Matrix (Fin (2 * m)) (Fin (2 * m)) R)ᵀ * Matrix.symplecticBlockDiag m R *
        (g : Matrix (Fin (2 * m)) (Fin (2 * m)) R)).submatrix e.symm e.symm := by
    rw [← hJ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [heq, ← hJ]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using
    congrArg (fun M ↦ M.submatrix e e) h

/-- Group isomorphism identifying `stdSymplecticSubgroup m R` with `TauCeti.GLSymplecticFin m R`
via `Equiv.reindexGL` along `(Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv`. -/
def stdSymplecticEquivGLSymplecticFin (m : ℕ) (R : Type*) [CommRing R] :
    stdSymplecticSubgroup m R ≃* TauCeti.GLSymplecticFin m R where
  toFun g :=
    ⟨Equiv.reindexGL ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv) R g.val,
      (mem_stdSymplecticSubgroup_iff_reindexGL m R g.val).mp g.property⟩
  invFun g :=
    ⟨(Equiv.reindexGL
      ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv) R).symm g.val, by
      rw [mem_stdSymplecticSubgroup_iff_reindexGL, MulEquiv.apply_symm_apply]; exact g.property⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply _ g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply _ g.val)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

/-- Coercing `stdSymplecticEquivGLSymplecticFin m R g` to `GL (Fin (m + m)) R` agrees with
`Equiv.reindexGL`. -/
@[simp, grind =]
theorem coe_stdSymplecticEquivGLSymplecticFin (m : ℕ) (R : Type*) [CommRing R]
    (g : stdSymplecticSubgroup m R) :
    ((stdSymplecticEquivGLSymplecticFin m R g : TauCeti.GLSymplecticFin m R) :
        GL (Fin (m + m)) R) =
      Equiv.reindexGL ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv) R
        (g : GL (Fin (2 * m)) R) := by rfl

/-- Every element of `stdSymplecticSubgroup m R` has determinant `1`. -/
theorem mem_stdSymplecticSubgroup_det_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin (2 * m)) R} (hg : g ∈ stdSymplecticSubgroup m R) : det g = 1 := by
  let e := (Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv
  have hdet1 : ((Equiv.reindexGL e R g : GL (Fin (m + m)) R) :
      Matrix (Fin (m + m)) (Fin (m + m)) R).det = 1 :=
    TauCeti.GLSymplecticFin.det_eq_one
      ⟨Equiv.reindexGL e R g, (mem_stdSymplecticSubgroup_iff_reindexGL m R g).mp hg⟩
  rw [Equiv.coe_reindexGL, Matrix.det_submatrix_equiv_self] at hdet1; exact Units.ext hdet1

/-- For any `φ` congruent to `Matrix.symplecticBlockDiag m R`, every element of
`formPreservingSubgroup φ` has determinant `1`. -/
theorem mem_formPreservingSubgroup_det_eq_one_of_congr {m : ℕ} {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * m)) (Fin (2 * m)) R} {h : GL (Fin (2 * m)) R}
    (hφ : φ = (h : Matrix (Fin (2 * m)) (Fin (2 * m)) R)ᵀ * Matrix.symplecticBlockDiag m R *
      (h : Matrix (Fin (2 * m)) (Fin (2 * m)) R))
    {g : GL (Fin (2 * m)) R} (hg : g ∈ formPreservingSubgroup φ) : det g = 1 := by
  have hdet := mem_stdSymplecticSubgroup_det_eq_one
    ((mem_formPreservingSubgroup_iff_conj hφ g).mp hg)
  simp only [map_mul, map_inv] at hdet; rw [mul_right_comm, mul_inv_cancel, one_mul] at hdet
  exact hdet

private theorem symplecticBlockDiag_one_eq (R : Type*) [CommRing R] :
    Matrix.symplecticBlockDiag 1 R = !![0, 1; -1, 0] := by
  ext i j; rw [Matrix.symplecticBlockDiag_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Positive integral witness: `!![1, 1; 0, 1]` belongs to `stdSymplecticSubgroup 1 ℤ`. -/
theorem exists_mem_stdSymplecticSubgroup_int :
    ∃ g : GL (Fin (2 * 1)) ℤ, (g : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) = !![1, 1; 0, 1] ∧
      g ∈ stdSymplecticSubgroup 1 ℤ := by
  refine ⟨⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩, rfl, ?_⟩
  rw [mem_stdSymplecticSubgroup_iff, symplecticBlockDiag_one_eq]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Negative integral witness: `!![1, 0; 0, -1]` in `GL (Fin (2 * 1)) ℤ` is not symplectic. -/
theorem exists_not_mem_stdSymplecticSubgroup_int :
    ∃ g : GL (Fin (2 * 1)) ℤ, (g : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) = !![1, 0; 0, -1] ∧
      g ∉ stdSymplecticSubgroup 1 ℤ := by
  refine ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩, rfl, fun hg ↦ ?_⟩
  have hdet := congrArg Units.val (mem_stdSymplecticSubgroup_det_eq_one hg)
  have hval : (!![1, 0; 0, -1] : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ).det = -1 := by decide
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hdet
  change (!![1, 0; 0, -1] : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ).det = 1 at hdet; omega

/-- Negative rational witness: `!![2, 0; 0, 1]` in `GL (Fin (2 * 1)) ℚ` is not symplectic. -/
theorem exists_not_mem_stdSymplecticSubgroup_rat :
    ∃ g : GL (Fin (2 * 1)) ℚ, (g : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ) = !![2, 0; 0, 1] ∧
      g ∉ stdSymplecticSubgroup 1 ℚ := by
  refine ⟨⟨!![2, 0; 0, 1], !![2⁻¹, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩, rfl, fun hg ↦ ?_⟩
  have hdet := congrArg Units.val (mem_stdSymplecticSubgroup_det_eq_one hg)
  have hval : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det = 2 := by
    rw [Matrix.det_fin_two]; norm_num
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hdet
  change (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det = 1 at hdet; linarith

/-- Positive congruence witness: `!![1, 2; 0, 1]` lies in level `(2)` of
`stdSymplecticSubgroup 1 ℤ`. -/
theorem exists_mem_formCongruenceSubgroup_int :
    ∃ g : GL (Fin (2 * 1)) ℤ, (g : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) = !![1, 2; 0, 1] ∧
      g ∈ formCongruenceSubgroup (Matrix.symplecticBlockDiag 1 ℤ) (Ideal.span {(2 : ℤ)}) := by
  let g : GL (Fin (2 * 1)) ℤ :=
    ⟨!![1, 2; 0, 1], !![1, -2; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> decide,
      by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  refine ⟨g, rfl, mem_formCongruenceSubgroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_formPreservingSubgroup_iff, symplecticBlockDiag_one_eq]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; simp only [GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply]
    have h2 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    fin_cases i <;> fin_cases j <;> simp [g, h2]

/-- Negative congruence witness: `!![1, 1; 0, 1]` is symplectic but not in level `(2)`. -/
theorem exists_not_mem_formCongruenceSubgroup_int :
    ∃ g : GL (Fin (2 * 1)) ℤ, g ∈ stdSymplecticSubgroup 1 ℤ ∧
      g ∉ formCongruenceSubgroup (Matrix.symplecticBlockDiag 1 ℤ) (Ideal.span {(2 : ℤ)}) := by
  obtain ⟨g, hg_eq, hg_symp⟩ := exists_mem_stdSymplecticSubgroup_int
  refine ⟨g, hg_symp, fun hcong ↦ ?_⟩
  have h01 := congrArg (fun x : GL (Fin (2 * 1)) (ℤ ⧸ Ideal.span {(2 : ℤ)}) ↦ x 0 1)
    (mem_formCongruenceSubgroup_iff.mp hcong).2
  simp only [GeneralLinearGroup.map_apply, hg_eq, Units.val_one, Matrix.one_apply, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin (2 * 1)) ≠ 1 by decide, ↓reduceIte] at h01
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h01; omega

end StdSymplectic

end Matrix.GeneralLinearGroup
