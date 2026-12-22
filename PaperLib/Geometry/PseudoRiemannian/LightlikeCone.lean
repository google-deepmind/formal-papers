module

public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lightlike Cones, Causal Subspaces, and Asymptotic Orthonormal Frames

This module develops pseudo-Euclidean causal subspace geometry, Lorentzian null cones
$\mathbb{Q}^{n+1} \subset E_1^{n+2}$, and asymptotic versus pseudo-orthonormal moving frames in
$E_1^{n+2} = (\mathbb{R}^{n+2}, \langle \cdot, \cdot \rangle)$, built directly on
`PseudoEuclidean` (`MovingFrame`, `HyperbolicQuadric`) and `LinearMap.BilinForm` causal predicates
from `TauCeti.LinearAlgebra.BilinearForm.CausalCharacter`.

## Main declarations

- `PseudoEuclidean.pseudoEuclideanBilin`, `PseudoEuclidean.pseudoEuclideanQuad`, and bridges to
  `PseudoEuclidean.pseudoEuclideanInner`
- `PseudoEuclidean.IsSpacelikeSubspace`, `PseudoEuclidean.IsTimelikeSubspace`,
  `PseudoEuclidean.IsDegenerateSubspace`, mutual exclusion, and
  `PseudoEuclidean.isSpacelikeSubspace_or_isTimelikeSubspace_or_isDegenerateSubspace`
- `PseudoEuclidean.pseudoNullCone`, `PseudoEuclidean.lorentzSign`, `PseudoEuclidean.lorentzBilin`,
  `PseudoEuclidean.lorentzInner`, curve differentiation rules, causal bridges to
  `LinearMap.BilinForm`, `PseudoEuclidean.lightlikeCone`, and Lorentzian null-orthogonality
  (`PseudoEuclidean.lorentzInner_self_nonneg_of_ortho_null`,
  `PseudoEuclidean.lorentzInner_self_eq_zero_iff_of_ortho_null`,
  `PseudoEuclidean.lorentzInner_self_pos_of_ortho_null_not_smul`,
  `PseudoEuclidean.isSpacelike_of_ortho_null_not_smul`,
  `PseudoEuclidean.isDegenerateSubspace_ortho_null`)
- `PseudoEuclidean.AsymptoticOrthoFrame`, `PseudoEuclidean.PseudoOrthoFrame`, their inverse
  conversions (`toAsymptotic`, `toPseudo`), `PseudoEuclidean.PseudoOrthoFrame.toFrameVec`,
  `PseudoEuclidean.PseudoOrthoFrame.isPseudoOrthonormalFrame`,
  `PseudoEuclidean.stdPseudoOrthoFrame`, `PseudoEuclidean.stdAsymptoticOrthoFrame`,
  coordinate expansion (`decomp`, `inner_eq`, `normSq_eq`),
  `PseudoEuclidean.AsymptoticOrthoFrame.spacelikeNormalSubspace`,
  `PseudoEuclidean.existsUnique_transversalNull`, and non-vacuity/separation witnesses

## References

* Fatma Almaz, Handan Oztekin, *A review on the Vn-slant helices in lightlike cone Qn+1 En+2*,
  arXiv:2510.20396 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PseudoEuclidean

/-! ### 1. Pseudo-Euclidean Forms and Causal Subspaces -/

section PseudoEuclideanForms

/-- Standard pseudo-Euclidean bilinear form of index `s` on `Fin m → ℝ`. -/
def pseudoEuclideanBilin (m s : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  signedBilinForm (pseudoEuclideanSign m s)

theorem pseudoEuclideanBilin_def (m s : ℕ) :
    pseudoEuclideanBilin m s = signedBilinForm (pseudoEuclideanSign m s) := rfl

@[simp, grind =] theorem pseudoEuclideanBilin_apply (m s : ℕ) (u v : Fin m → ℝ) :
    pseudoEuclideanBilin m s u v =
      ∑ i : Fin m, (if (i : ℕ) < m - s then (1 : ℝ) else -1) * u i * v i := by
  simp [pseudoEuclideanBilin_def]

theorem isSymm_pseudoEuclideanBilin (m s : ℕ) : (pseudoEuclideanBilin m s).IsSymm :=
  isSymm_signedBilinForm (pseudoEuclideanSign m s)

theorem nondegenerate_pseudoEuclideanBilin (m s : ℕ) : (pseudoEuclideanBilin m s).Nondegenerate :=
  nondegenerate_signedBilinForm (isCausalSignVec_pseudoEuclideanSign m s)

theorem bijective_pseudoEuclideanBilin (m s : ℕ) :
    Function.Bijective (pseudoEuclideanBilin m s) :=
  bijective_signedBilinForm (isCausalSignVec_pseudoEuclideanSign m s)

theorem pseudoEuclideanInner_eq_bilin (m s : ℕ) (u v : Fin m → ℝ) :
    pseudoEuclideanInner m s u v = pseudoEuclideanBilin m s u v := rfl

/-- Standard pseudo-Euclidean quadratic form of index `s` on `Fin m → ℝ`. -/
def pseudoEuclideanQuad (m s : ℕ) : QuadraticForm ℝ (Fin m → ℝ) :=
  (pseudoEuclideanBilin m s).toQuadraticMap

theorem pseudoEuclideanQuad_def (m s : ℕ) :
    pseudoEuclideanQuad m s = (pseudoEuclideanBilin m s).toQuadraticMap := rfl

@[simp, grind =] theorem pseudoEuclideanQuad_apply (m s : ℕ) (u : Fin m → ℝ) :
    pseudoEuclideanQuad m s u =
      ∑ i : Fin m, (if (i : ℕ) < m - s then (1 : ℝ) else -1) * u i * u i := by
  simp [pseudoEuclideanQuad_def]

theorem pseudoEuclideanQuad_eq_inner (m s : ℕ) (u : Fin m → ℝ) :
    pseudoEuclideanQuad m s u = pseudoEuclideanInner m s u u := by
  simp [pseudoEuclideanQuad_def]

end PseudoEuclideanForms

section CausalSubspaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (B : LinearMap.BilinForm ℝ V) (S : Submodule ℝ V)

/-- A subspace `S` is **spacelike** for `B` if `B v v > 0` for every nonzero `v ∈ S`. -/
def IsSpacelikeSubspace : Prop := ∀ v ∈ S, v ≠ 0 → 0 < B v v

theorem isSpacelikeSubspace_def :
    IsSpacelikeSubspace B S = (∀ v ∈ S, v ≠ 0 → 0 < B v v) := rfl

@[simp, grind =] theorem isSpacelikeSubspace_iff :
    IsSpacelikeSubspace B S ↔ ∀ v ∈ S, v ≠ 0 → 0 < B v v := Iff.rfl

/-- A subspace `S` is **degenerate** for `B` if `B.restrict S` fails to be nondegenerate. -/
def IsDegenerateSubspace : Prop := ¬ (B.restrict S).Nondegenerate

theorem isDegenerateSubspace_def :
    IsDegenerateSubspace B S = ¬ (B.restrict S).Nondegenerate := rfl

@[simp, grind =] theorem isDegenerateSubspace_iff :
    IsDegenerateSubspace B S ↔ ¬ (B.restrict S).Nondegenerate := Iff.rfl

/-- A subspace `S` is **timelike** for `B` if `B.restrict S` is nondegenerate and `S` contains
some vector `v` with `B v v < 0`. -/
def IsTimelikeSubspace : Prop := (B.restrict S).Nondegenerate ∧ ∃ v ∈ S, B v v < 0

theorem isTimelikeSubspace_def :
    IsTimelikeSubspace B S = ((B.restrict S).Nondegenerate ∧ ∃ v ∈ S, B v v < 0) := rfl

@[simp, grind =] theorem isTimelikeSubspace_iff :
    IsTimelikeSubspace B S ↔ (B.restrict S).Nondegenerate ∧ ∃ v ∈ S, B v v < 0 := Iff.rfl

variable {B S}

/-- The restriction of a symmetric bilinear form to a spacelike subspace is nondegenerate. -/
theorem IsSpacelikeSubspace.nondegenerate_restrict (hs : IsSpacelikeSubspace B S)
    (hB : B.IsSymm) : (B.restrict S).Nondegenerate := by
  have hsep : (B.restrict S).SeparatingLeft := fun ⟨v, hvS⟩ hv ↦ by
    by_contra hv0
    have hpos : 0 < B v v := hs v hvS (fun h ↦ hv0 (Subtype.ext h))
    have hzero : B v v = 0 := by simpa using hv ⟨v, hvS⟩
    linarith
  refine ⟨hsep, fun ⟨w, hwS⟩ hw ↦ hsep ⟨w, hwS⟩ fun ⟨v, hvS⟩ ↦ ?_⟩
  have hvw : (B.restrict S) ⟨v, hvS⟩ ⟨w, hwS⟩ = 0 := hw ⟨v, hvS⟩
  simpa [LinearMap.BilinForm.restrict_apply, hB.eq v w] using hvw

theorem IsSpacelikeSubspace.not_isDegenerateSubspace (hs : IsSpacelikeSubspace B S)
    (hB : B.IsSymm) : ¬ IsDegenerateSubspace B S := fun hdeg ↦ hdeg (hs.nondegenerate_restrict hB)

theorem IsSpacelikeSubspace.not_isTimelikeSubspace (hs : IsSpacelikeSubspace B S) :
    ¬ IsTimelikeSubspace B S := by
  rintro ⟨_, v, hvS, hvneg⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvneg
  linarith [hs v hvS hv0]

theorem IsTimelikeSubspace.not_isDegenerateSubspace (ht : IsTimelikeSubspace B S) :
    ¬ IsDegenerateSubspace B S := fun hdeg ↦ hdeg ht.1

/-- **Causal subspace trichotomy**: for any symmetric bilinear form `B` on an `ℝ`-vector space,
every subspace `S` is spacelike, timelike, or degenerate. -/
theorem isSpacelikeSubspace_or_isTimelikeSubspace_or_isDegenerateSubspace
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (S : Submodule ℝ V) :
    IsSpacelikeSubspace B S ∨ IsTimelikeSubspace B S ∨ IsDegenerateSubspace B S := by
  by_cases hnd : (B.restrict S).Nondegenerate
  · by_cases hs : IsSpacelikeSubspace B S
    · exact Or.inl hs
    · refine Or.inr (Or.inl ⟨hnd, ?_⟩)
      rw [isSpacelikeSubspace_iff] at hs; push Not at hs
      obtain ⟨v, hvS, hv0, hvle⟩ := hs
      rcases lt_or_eq_of_le hvle with hvlt | hveq
      · exact ⟨v, hvS, hvlt⟩
      · have hex : ∃ w : S, B.restrict S ⟨v, hvS⟩ w ≠ 0 := by
          by_contra hall; push Not at hall
          exact hv0 (congrArg Subtype.val (hnd.1 ⟨v, hvS⟩ hall))
        obtain ⟨⟨w, hwS⟩, hvw⟩ := hex
        have hvw' : B v w ≠ 0 := hvw
        let t : ℝ := -(B w w + 1) / (2 * B v w)
        refine ⟨w + t • v, S.add_mem hwS (S.smul_mem t hvS), ?_⟩
        have hexp : B (w + t • v) (w + t • v) = B w w + 2 * t * B v w + t ^ 2 * B v v := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hB.eq w v]
          ring
        have ht : 2 * t * B v w = -(B w w + 1) := by dsimp [t]; field_simp [hvw']
        rw [hexp, hveq, mul_zero, add_zero, ht]; norm_num
  · exact Or.inr (Or.inr hnd)

end CausalSubspaces

/-! ### 2. Null Cones, Lorentzian Space `E_1^{n+2}`, and Lightlike Cone `ℚ^{n+1}` -/

section NullConeAndLorentz

/-- Centered pseudo-Riemannian null cone `{x | ⟨x - c, x - c⟩ = 0}` of index `s` in `Fin m → ℝ`.
-/
def pseudoNullCone (m s : ℕ) (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | pseudoEuclideanInner m s (x - c) (x - c) = 0}

theorem pseudoNullCone_def (m s : ℕ) (c : Fin m → ℝ) :
    pseudoNullCone m s c = {x | pseudoEuclideanInner m s (x - c) (x - c) = 0} := rfl

@[simp, grind =] theorem mem_pseudoNullCone_iff {m s : ℕ} {c x : Fin m → ℝ} :
    x ∈ pseudoNullCone m s c ↔ pseudoEuclideanInner m s (x - c) (x - c) = 0 := Iff.rfl

theorem center_mem_pseudoNullCone (m s : ℕ) (c : Fin m → ℝ) : c ∈ pseudoNullCone m s c := by
  simp [pseudoNullCone_def]

theorem smul_sub_mem_pseudoNullCone {m s : ℕ} {c x : Fin m → ℝ} (t : ℝ)
    (hx : x ∈ pseudoNullCone m s c) : c + t • (x - c) ∈ pseudoNullCone m s c := by
  rw [mem_pseudoNullCone_iff] at hx ⊢
  rw [add_sub_cancel_left, pseudoEuclideanInner_def, signedInner_smul_left,
    signedInner_smul_right, ← pseudoEuclideanInner_def, hx, mul_zero, mul_zero]

/-- Standard Lorentzian causal sign vector on `Fin (n + 2)` with `n + 1` spacelike signs `+1`
followed by one timelike sign `-1` at `Fin.last (n + 1)`. -/
def lorentzSign (n : ℕ) : Fin (n + 2) → ℝ := pseudoEuclideanSign (n + 2) 1

theorem lorentzSign_def (n : ℕ) : lorentzSign n = pseudoEuclideanSign (n + 2) 1 := rfl

@[simp, grind =] theorem lorentzSign_castSucc (n : ℕ) (i : Fin (n + 1)) :
    lorentzSign n i.castSucc = 1 := by
  rw [lorentzSign_def, pseudoEuclideanSign_apply, ite_eq_left_iff]
  intro h; exfalso; have := i.isLt; simp only [Fin.val_castSucc] at h; omega

@[simp, grind =] theorem lorentzSign_last (n : ℕ) : lorentzSign n (Fin.last (n + 1)) = -1 := by
  rw [lorentzSign_def, pseudoEuclideanSign_apply, ite_eq_right_iff]; intro h; simp at h

theorem isCausalSignVec_lorentzSign (n : ℕ) : IsCausalSignVec (lorentzSign n) :=
  isCausalSignVec_pseudoEuclideanSign (n + 2) 1

/-- Lorentzian bilinear form `signedBilinForm (lorentzSign n)` on `Fin (n + 2) → ℝ`. -/
def lorentzBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin (n + 2) → ℝ) :=
  signedBilinForm (lorentzSign n)

theorem lorentzBilin_def (n : ℕ) : lorentzBilin n = signedBilinForm (lorentzSign n) := rfl

theorem isSymm_lorentzBilin (n : ℕ) : (lorentzBilin n).IsSymm :=
  isSymm_signedBilinForm (lorentzSign n)

theorem nondegenerate_lorentzBilin (n : ℕ) : (lorentzBilin n).Nondegenerate :=
  nondegenerate_signedBilinForm (isCausalSignVec_lorentzSign n)

theorem bijective_lorentzBilin (n : ℕ) : Function.Bijective (lorentzBilin n) :=
  bijective_signedBilinForm (isCausalSignVec_lorentzSign n)

/-- Lorentzian inner product `⟨u, v⟩ = ∑_{i ≤ n} u_i v_i - u_{n+1} v_{n+1}` on `E_1^{n+2}`. -/
def lorentzInner (n : ℕ) (u v : Fin (n + 2) → ℝ) : ℝ := signedInner (lorentzSign n) u v

theorem lorentzInner_def (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u v = signedInner (lorentzSign n) u v := rfl

@[simp low, grind =] theorem lorentzInner_apply (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u v =
      (∑ i : Fin (n + 1), u i.castSucc * v i.castSucc) -
        u (Fin.last (n + 1)) * v (Fin.last (n + 1)) := by
  rw [lorentzInner_def, signedInner_apply, Fin.sum_univ_castSucc]
  simp only [lorentzSign_castSucc, lorentzSign_last, one_mul, neg_mul]; ring

theorem lorentzInner_eq_sum (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u v = ∑ i : Fin (n + 2), lorentzSign n i * u i * v i :=
  signedInner_apply (lorentzSign n) u v

theorem lorentzInner_eq_bilin (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u v = lorentzBilin n u v := rfl

theorem lorentzInner_comm (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u v = lorentzInner n v u := signedInner_comm (lorentzSign n) u v

@[simp] theorem lorentzInner_zero_left (n : ℕ) (v : Fin (n + 2) → ℝ) :
    lorentzInner n 0 v = 0 := signedInner_zero_left (lorentzSign n) v

@[simp] theorem lorentzInner_zero_right (n : ℕ) (u : Fin (n + 2) → ℝ) :
    lorentzInner n u 0 = 0 := signedInner_zero_right (lorentzSign n) u

theorem lorentzInner_add_left (n : ℕ) (u₁ u₂ v : Fin (n + 2) → ℝ) :
    lorentzInner n (u₁ + u₂) v = lorentzInner n u₁ v + lorentzInner n u₂ v :=
  signedInner_add_left (lorentzSign n) u₁ u₂ v

theorem lorentzInner_add_right (n : ℕ) (u v₁ v₂ : Fin (n + 2) → ℝ) :
    lorentzInner n u (v₁ + v₂) = lorentzInner n u v₁ + lorentzInner n u v₂ :=
  signedInner_add_right (lorentzSign n) u v₁ v₂

theorem lorentzInner_sub_left (n : ℕ) (u₁ u₂ v : Fin (n + 2) → ℝ) :
    lorentzInner n (u₁ - u₂) v = lorentzInner n u₁ v - lorentzInner n u₂ v :=
  signedInner_sub_left (lorentzSign n) u₁ u₂ v

theorem lorentzInner_sub_right (n : ℕ) (u v₁ v₂ : Fin (n + 2) → ℝ) :
    lorentzInner n u (v₁ - v₂) = lorentzInner n u v₁ - lorentzInner n u v₂ :=
  signedInner_sub_right (lorentzSign n) u v₁ v₂

theorem lorentzInner_neg_left (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n (-u) v = -lorentzInner n u v := signedInner_neg_left (lorentzSign n) u v

theorem lorentzInner_neg_right (n : ℕ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u (-v) = -lorentzInner n u v := signedInner_neg_right (lorentzSign n) u v

theorem lorentzInner_smul_left (n : ℕ) (c : ℝ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n (c • u) v = c * lorentzInner n u v := signedInner_smul_left (lorentzSign n) c u v

theorem lorentzInner_smul_right (n : ℕ) (c : ℝ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n u (c • v) = c * lorentzInner n u v :=
  signedInner_smul_right (lorentzSign n) c u v

theorem lorentzInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (n + 2) → ℝ)
    (v : Fin (n + 2) → ℝ) : lorentzInner n (∑ a ∈ s, f a) v = ∑ a ∈ s, lorentzInner n (f a) v :=
  signedInner_sum_left (lorentzSign n) s f v

theorem lorentzInner_sum_right {n : ℕ} {ι : Type*} (u : Fin (n + 2) → ℝ) (s : Finset ι)
    (f : ι → Fin (n + 2) → ℝ) :
    lorentzInner n u (∑ a ∈ s, f a) = ∑ a ∈ s, lorentzInner n u (f a) :=
  signedInner_sum_right (lorentzSign n) u s f

private lemma lorentzInner_sub_smul_self (n : ℕ) (a b : ℝ) (u v : Fin (n + 2) → ℝ) :
    lorentzInner n (a • u - b • v) (a • u - b • v) =
      a ^ 2 * lorentzInner n u u - 2 * a * b * lorentzInner n u v + b ^ 2 * lorentzInner n v v := by
  rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
    lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
    lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
    lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_comm n v u]; ring

private lemma lorentzInner_sub_smul_right_self (n : ℕ) (u v : Fin (n + 2) → ℝ) (b : ℝ) :
    lorentzInner n (u - b • v) (u - b • v) =
      lorentzInner n u u - 2 * b * lorentzInner n u v + b ^ 2 * lorentzInner n v v := by
  simpa using lorentzInner_sub_smul_self n 1 b u v

theorem hasDerivAt_lorentzInner (n : ℕ) {u v : ℝ → Fin (n + 2) → ℝ}
    {u' v' : Fin (n + 2) → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzInner n (u s) (v s))
      (lorentzInner n u' (v t) + lorentzInner n (u t) v') t :=
  hasDerivAt_signedInner (lorentzSign n) hu hv

theorem hasDerivAt_lorentzInner_right (n : ℕ) (u : Fin (n + 2) → ℝ)
    {v : ℝ → Fin (n + 2) → ℝ} {v' : Fin (n + 2) → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzInner n u (v s)) (lorentzInner n u v') t := by
  simpa using hasDerivAt_lorentzInner n (hasDerivAt_const t u) hv

theorem hasDerivAt_lorentzInner_left (n : ℕ) {u : ℝ → Fin (n + 2) → ℝ}
    {u' : Fin (n + 2) → ℝ} (v : Fin (n + 2) → ℝ) {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ lorentzInner n (u s) v) (lorentzInner n u' v) t := by
  simpa using hasDerivAt_lorentzInner n hu (hasDerivAt_const t v)

theorem deriv_lorentzInner_right (n : ℕ) (u : Fin (n + 2) → ℝ)
    {v : ℝ → Fin (n + 2) → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ lorentzInner n u (v s)) t = lorentzInner n u (deriv v t) :=
  (hasDerivAt_lorentzInner_right n u hv.hasDerivAt).deriv

theorem deriv_lorentzInner_left (n : ℕ) {u : ℝ → Fin (n + 2) → ℝ}
    (v : Fin (n + 2) → ℝ) {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ lorentzInner n (u s) v) t = lorentzInner n (deriv u t) v :=
  (hasDerivAt_lorentzInner_left n v hu.hasDerivAt).deriv

section LorentzCausalBridges
variable (n : ℕ) (v : Fin (n + 2) → ℝ)

theorem isSpacelike_lorentzBilin_iff :
    (lorentzBilin n).IsSpacelike v ↔ 0 < lorentzInner n v v ∨ v = 0 :=
  LinearMap.BilinForm.isSpacelike_iff

theorem isTimelike_lorentzBilin_iff :
    (lorentzBilin n).IsTimelike v ↔ lorentzInner n v v < 0 :=
  LinearMap.BilinForm.isTimelike_iff

theorem isNull_lorentzBilin_iff :
    (lorentzBilin n).IsNull v ↔ lorentzInner n v v = 0 ∧ v ≠ 0 :=
  LinearMap.BilinForm.isNull_iff

theorem isCausal_lorentzBilin_iff :
    (lorentzBilin n).IsCausal v ↔ lorentzInner n v v ≤ 0 ∧ v ≠ 0 :=
  LinearMap.BilinForm.isCausal_iff
end LorentzCausalBridges

/-- The **lightlike cone** `ℚ^{n+1} = {x ∈ E_1^{n+2} | ⟨x, x⟩ = 0}` centered at the origin. -/
def lightlikeCone (n : ℕ) : Set (Fin (n + 2) → ℝ) := pseudoNullCone (n + 2) 1 0

theorem lightlikeCone_def (n : ℕ) : lightlikeCone n = pseudoNullCone (n + 2) 1 0 := rfl

@[simp, grind =] theorem mem_lightlikeCone_iff {n : ℕ} {x : Fin (n + 2) → ℝ} :
    x ∈ lightlikeCone n ↔ lorentzInner n x x = 0 := by
  simp [lightlikeCone_def, lorentzInner_def, lorentzSign_def]

theorem isNull_lorentzBilin_iff_mem_lightlikeCone {n : ℕ} {x : Fin (n + 2) → ℝ} :
    (lorentzBilin n).IsNull x ↔ x ∈ lightlikeCone n ∧ x ≠ 0 :=
  (isNull_lorentzBilin_iff n x).trans (and_congr_left' mem_lightlikeCone_iff.symm)

theorem mem_lightlikeCone_iff_isNull_or_eq_zero {n : ℕ} {x : Fin (n + 2) → ℝ} :
    x ∈ lightlikeCone n ↔ (lorentzBilin n).IsNull x ∨ x = 0 := by
  rw [mem_lightlikeCone_iff, isNull_lorentzBilin_iff]
  by_cases hx : x = 0 <;> simp [hx]

theorem smul_mem_lightlikeCone {n : ℕ} (t : ℝ) {x : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) : t • x ∈ lightlikeCone n := by
  rw [mem_lightlikeCone_iff] at hx ⊢
  rw [lorentzInner_smul_left, lorentzInner_smul_right, hx, mul_zero, mul_zero]

private lemma lorentz_last_ne_zero_of_null {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) : x (Fin.last (n + 1)) ≠ 0 := by
  intro hlast
  rw [mem_lightlikeCone_iff, lorentzInner_apply, hlast, mul_zero, sub_zero] at hx
  have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (x i.castSucc)) |>.mp hx
  apply hx0; ext i
  cases i using Fin.lastCases with
  | last => exact hlast
  | cast j => exact mul_self_eq_zero.mp (hsum j (Finset.mem_univ j))

/-- **Lorentzian null-orthogonality (causal positivity)**: any `w` orthogonal to a nonzero null
vector `x ∈ lightlikeCone n` satisfies `0 ≤ lorentzInner n w w`. -/
theorem lorentzInner_self_nonneg_of_ortho_null {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0) :
    0 ≤ lorentzInner n w w := by
  have hlast := lorentz_last_ne_zero_of_null hx hx0
  let u : Fin (n + 2) → ℝ := x (Fin.last (n + 1)) • w - w (Fin.last (n + 1)) • x
  have hu_nn : 0 ≤ lorentzInner n u u := by
    rw [lorentzInner_apply, show u (Fin.last (n + 1)) = 0 from by dsimp [u]; ring, mul_zero,
      sub_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i.castSucc)
  have hu_eq : lorentzInner n u u = x (Fin.last (n + 1)) ^ 2 * lorentzInner n w w := by
    rw [lorentzInner_sub_smul_self, lorentzInner_comm n w x, hxw, mem_lightlikeCone_iff.mp hx]; ring
  rw [hu_eq] at hu_nn
  exact nonneg_of_mul_nonneg_right hu_nn (sq_pos_of_ne_zero hlast)

/-- **Lorentzian null-orthogonality (equality case)**: `w` orthogonal to a nonzero null vector `x`
is null if and only if `w` is a scalar multiple of `x`. -/
theorem lorentzInner_self_eq_zero_iff_of_ortho_null {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0) :
    lorentzInner n w w = 0 ↔ ∃ c : ℝ, w = c • x := by
  constructor
  · intro hww
    have hlast := lorentz_last_ne_zero_of_null hx hx0
    let u : Fin (n + 2) → ℝ := x (Fin.last (n + 1)) • w - w (Fin.last (n + 1)) • x
    have hu_last : u (Fin.last (n + 1)) = 0 := by dsimp [u]; ring
    have hu0 : lorentzInner n u u = 0 := by
      rw [lorentzInner_sub_smul_self, lorentzInner_comm n w x, hxw, mem_lightlikeCone_iff.mp hx,
        hww]
      ring
    rw [lorentzInner_apply, hu_last, mul_zero, sub_zero] at hu0
    have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (u i.castSucc))
      |>.mp hu0
    have hu_zero : u = 0 := by
      ext i; cases i using Fin.lastCases with
      | last => exact hu_last
      | cast j => exact mul_self_eq_zero.mp (hsum j (Finset.mem_univ j))
    refine ⟨w (Fin.last (n + 1)) / x (Fin.last (n + 1)), ?_⟩
    have hsm : x (Fin.last (n + 1)) • w = w (Fin.last (n + 1)) • x := sub_eq_zero.mp hu_zero
    calc w = (x (Fin.last (n + 1)))⁻¹ • (x (Fin.last (n + 1)) • w) := by
          rw [smul_smul, inv_mul_cancel₀ hlast, one_smul]
      _ = (w (Fin.last (n + 1)) / x (Fin.last (n + 1))) • x := by
          rw [hsm, smul_smul, div_eq_inv_mul, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [lorentzInner_smul_left, lorentzInner_smul_right, mem_lightlikeCone_iff.mp hx, mul_zero,
      mul_zero]

theorem lorentzInner_self_pos_of_ortho_null_not_smul {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0)
    (hne : ∀ c : ℝ, w ≠ c • x) : 0 < lorentzInner n w w := by
  have hnn := lorentzInner_self_nonneg_of_ortho_null hx hx0 hxw
  have hne0 : lorentzInner n w w ≠ 0 := fun h0 ↦
    let ⟨c, hc⟩ := (lorentzInner_self_eq_zero_iff_of_ortho_null hx hx0 hxw).mp h0; hne c hc
  exact lt_of_le_of_ne hnn hne0.symm

theorem isSpacelike_of_ortho_null_not_smul {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0)
    (hne : ∀ c : ℝ, w ≠ c • x) : (lorentzBilin n).IsSpacelike w :=
  (isSpacelike_lorentzBilin_iff n w).mpr
    (Or.inl (lorentzInner_self_pos_of_ortho_null_not_smul hx hx0 hxw hne))

theorem mem_ker_lorentzBilin_iff {n : ℕ} (x w : Fin (n + 2) → ℝ) :
    w ∈ LinearMap.ker (lorentzBilin n x) ↔ lorentzInner n x w = 0 := Iff.rfl

theorem isDegenerateSubspace_ortho_null {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) :
    IsDegenerateSubspace (lorentzBilin n) (LinearMap.ker (lorentzBilin n x)) := by
  rw [isDegenerateSubspace_iff]; intro hnd
  have hx_mem : x ∈ LinearMap.ker (lorentzBilin n x) :=
    (mem_ker_lorentzBilin_iff x x).mpr (mem_lightlikeCone_iff.mp hx)
  exact hx0 (congrArg Subtype.val (hnd.1 ⟨x, hx_mem⟩ fun ⟨_, hw⟩ ↦ hw))

end NullConeAndLorentz

/-! ### 3. Asymptotic Orthonormal Frames and Pseudo-Orthonormal Frames -/

section AsymptoticAndPseudoFrames

/-- An **asymptotic orthonormal frame** `(x, y, V₁, ..., Vₙ)` in `E_1^{n+2}` consisting of two
transversal null vectors `x, y` with `⟨x, y⟩ = 1` and `n` orthonormal spacelike vectors `Vᵢ`. -/
@[ext]
structure AsymptoticOrthoFrame (n : ℕ) where
  /-- First null vector `x` lying on the lightlike cone. -/
  x : Fin (n + 2) → ℝ
  /-- Transversal null vector `y` dual to `x`. -/
  y : Fin (n + 2) → ℝ
  /-- Orthonormal spacelike frame vectors `V₀, ..., V_{n-1}`. -/
  V : Fin n → Fin (n + 2) → ℝ
  x_null : lorentzInner n x x = 0
  y_null : lorentzInner n y y = 0
  x_inner_y : lorentzInner n x y = 1
  x_inner_V : ∀ i : Fin n, lorentzInner n x (V i) = 0
  y_inner_V : ∀ i : Fin n, lorentzInner n y (V i) = 0
  V_orthonormal : ∀ i j : Fin n, lorentzInner n (V i) (V j) = if i = j then 1 else 0

/-- A **pseudo-orthonormal frame** `(E₁, ..., Eₙ, eSpace, eTime)` in `E_1^{n+2}` with `n + 1`
spacelike unit vectors and one timelike unit vector `eTime`. -/
@[ext]
structure PseudoOrthoFrame (n : ℕ) where
  /-- Orthonormal spacelike frame vectors `E₀, ..., E_{n-1}`. -/
  E : Fin n → Fin (n + 2) → ℝ
  /-- Unit spacelike basis vector `E_{n+1}`. -/
  eSpace : Fin (n + 2) → ℝ
  /-- Unit timelike basis vector `E_{n+2}`. -/
  eTime : Fin (n + 2) → ℝ
  E_orthonormal : ∀ i j : Fin n, lorentzInner n (E i) (E j) = if i = j then 1 else 0
  eSpace_norm : lorentzInner n eSpace eSpace = 1
  eTime_norm : lorentzInner n eTime eTime = -1
  eSpace_inner_time : lorentzInner n eSpace eTime = 0
  eSpace_inner_E : ∀ i : Fin n, lorentzInner n eSpace (E i) = 0
  eTime_inner_E : ∀ i : Fin n, lorentzInner n eTime (E i) = 0

private lemma inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_two_combine_pos {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (a + b) + (Real.sqrt 2)⁻¹ • (a - b)) = a := by
  rw [← smul_add, smul_smul, inv_sqrt_two_sq, show (a + b) + (a - b) = (2 : ℝ) • a from by
    rw [two_smul]; abel, smul_smul]
  norm_num

private lemma inv_sqrt_two_combine_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (a + b) - (Real.sqrt 2)⁻¹ • (a - b)) = b := by
  rw [← smul_sub, smul_smul, inv_sqrt_two_sq, show (a + b) - (a - b) = (2 : ℝ) • b from by
    rw [two_smul]; abel, smul_smul]
  norm_num

/-- Convert a `PseudoOrthoFrame` to an `AsymptoticOrthoFrame` via
`x = (eSpace + eTime) / √2`, `y = (eSpace - eTime) / √2`. -/
noncomputable def PseudoOrthoFrame.toAsymptotic {n : ℕ} (F : PseudoOrthoFrame n) :
    AsymptoticOrthoFrame n where
  x := (Real.sqrt 2)⁻¹ • (F.eSpace + F.eTime)
  y := (Real.sqrt 2)⁻¹ • (F.eSpace - F.eTime)
  V := F.E
  x_null := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left,
      lorentzInner_add_right, lorentzInner_add_right, lorentzInner_comm n F.eTime F.eSpace,
      F.eSpace_norm, F.eTime_norm, F.eSpace_inner_time]; ring
  y_null := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_sub_left,
      lorentzInner_sub_right, lorentzInner_sub_right, lorentzInner_comm n F.eTime F.eSpace,
      F.eSpace_norm, F.eTime_norm, F.eSpace_inner_time]; ring
  x_inner_y := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left,
      lorentzInner_sub_right, lorentzInner_sub_right, lorentzInner_comm n F.eTime F.eSpace,
      F.eSpace_norm, F.eTime_norm, F.eSpace_inner_time]
    linear_combination 2 * inv_sqrt_two_sq
  x_inner_V i := by
    rw [lorentzInner_smul_left, lorentzInner_add_left, F.eSpace_inner_E i,
      F.eTime_inner_E i, add_zero, mul_zero]
  y_inner_V i := by
    rw [lorentzInner_smul_left, lorentzInner_sub_left, F.eSpace_inner_E i,
      F.eTime_inner_E i, sub_zero, mul_zero]
  V_orthonormal := F.E_orthonormal

/-- Convert an `AsymptoticOrthoFrame` to a `PseudoOrthoFrame` via
`eSpace = (x + y) / √2`, `eTime = (x - y) / √2`. -/
noncomputable def AsymptoticOrthoFrame.toPseudo {n : ℕ} (F : AsymptoticOrthoFrame n) :
    PseudoOrthoFrame n where
  E := F.V
  eSpace := (Real.sqrt 2)⁻¹ • (F.x + F.y)
  eTime := (Real.sqrt 2)⁻¹ • (F.x - F.y)
  E_orthonormal := F.V_orthonormal
  eSpace_norm := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left,
      lorentzInner_add_right, lorentzInner_add_right, lorentzInner_comm n F.y F.x,
      F.x_null, F.y_null, F.x_inner_y]
    linear_combination 2 * inv_sqrt_two_sq
  eTime_norm := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_sub_left,
      lorentzInner_sub_right, lorentzInner_sub_right, lorentzInner_comm n F.y F.x,
      F.x_null, F.y_null, F.x_inner_y]
    linear_combination -2 * inv_sqrt_two_sq
  eSpace_inner_time := by
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left,
      lorentzInner_sub_right, lorentzInner_sub_right, lorentzInner_comm n F.y F.x,
      F.x_null, F.y_null, F.x_inner_y]; ring
  eSpace_inner_E i := by
    rw [lorentzInner_smul_left, lorentzInner_add_left, F.x_inner_V i,
      F.y_inner_V i, add_zero, mul_zero]
  eTime_inner_E i := by
    rw [lorentzInner_smul_left, lorentzInner_sub_left, F.x_inner_V i,
      F.y_inner_V i, sub_zero, mul_zero]

@[simp] theorem PseudoOrthoFrame.toAsymptotic_toPseudo {n : ℕ} (F : PseudoOrthoFrame n) :
    F.toAsymptotic.toPseudo = F := by
  ext i
  · rfl
  · exact congrFun (inv_sqrt_two_combine_pos F.eSpace F.eTime) i
  · exact congrFun (inv_sqrt_two_combine_neg F.eSpace F.eTime) i

@[simp] theorem AsymptoticOrthoFrame.toPseudo_toAsymptotic {n : ℕ} (F : AsymptoticOrthoFrame n) :
    F.toPseudo.toAsymptotic = F := by
  ext i
  · exact congrFun (inv_sqrt_two_combine_pos F.x F.y) i
  · exact congrFun (inv_sqrt_two_combine_neg F.x F.y) i
  · rfl

/-- Ordered tuple `Fin (n + 2) → Fin (n + 2) → ℝ` of vectors of a `PseudoOrthoFrame`. -/
def PseudoOrthoFrame.toFrameVec {n : ℕ} (F : PseudoOrthoFrame n) :
    Fin (n + 2) → Fin (n + 2) → ℝ := Fin.snoc (Fin.snoc F.E F.eSpace) F.eTime

@[simp] theorem PseudoOrthoFrame.toFrameVec_last {n : ℕ} (F : PseudoOrthoFrame n) :
    F.toFrameVec (Fin.last (n + 1)) = F.eTime := Fin.snoc_last _ _

@[simp] theorem PseudoOrthoFrame.toFrameVec_castSucc_last {n : ℕ} (F : PseudoOrthoFrame n) :
    F.toFrameVec (Fin.last n).castSucc = F.eSpace := by simp [PseudoOrthoFrame.toFrameVec]

@[simp] theorem PseudoOrthoFrame.toFrameVec_castSucc_castSucc {n : ℕ} (F : PseudoOrthoFrame n)
    (i : Fin n) : F.toFrameVec i.castSucc.castSucc = F.E i := by simp [PseudoOrthoFrame.toFrameVec]

/-- Every `PseudoOrthoFrame` defines an `IsPseudoOrthonormalFrame` for `lorentzSign n`. -/
theorem PseudoOrthoFrame.isPseudoOrthonormalFrame {n : ℕ} (F : PseudoOrthoFrame n) :
    IsPseudoOrthonormalFrame (lorentzSign n) (lorentzSign n) F.toFrameVec := by
  refine ⟨isCausalSignVec_lorentzSign n, fun a b ↦ ?_⟩
  change lorentzInner n (F.toFrameVec a) (F.toFrameVec b) = if a = b then lorentzSign n a else 0
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => simp [F.eTime_norm]
    | cast b' => cases b' using Fin.lastCases with
      | last => simp [lorentzInner_comm n F.eTime F.eSpace, F.eSpace_inner_time,
          (Fin.castSucc_lt_last _).ne']
      | cast j => simp [F.eTime_inner_E j, (Fin.castSucc_lt_last _).ne']
  | cast a' => cases a' using Fin.lastCases with
    | last => cases b using Fin.lastCases with
      | last => simp [F.eSpace_inner_time, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      | cast b' => cases b' using Fin.lastCases with
        | last => simp [F.eSpace_norm]
        | cast j =>
          have hne : (Fin.last n).castSucc ≠ j.castSucc.castSucc :=
            Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last j).symm
          simp [F.eSpace_inner_E j, hne]
    | cast i => cases b using Fin.lastCases with
      | last => simp [lorentzInner_comm n (F.E i) F.eTime, F.eTime_inner_E i,
          Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      | cast b' => cases b' using Fin.lastCases with
        | last =>
          have hne : i.castSucc.castSucc ≠ (Fin.last n).castSucc :=
            Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last i)
          simp [lorentzInner_comm n (F.E i) F.eSpace, F.eSpace_inner_E i, hne]
        | cast j =>
          by_cases hij : i = j
          · subst hij; simp [F.E_orthonormal]
          · have hij' : i.castSucc.castSucc ≠ j.castSucc.castSucc := fun h ↦
              hij (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
            simp [F.E_orthonormal i j, hij, hij']

/-- Standard pseudo-orthonormal frame in `E_1^{n+2}` formed by the coordinate basis vectors. -/
def stdPseudoOrthoFrame (n : ℕ) : PseudoOrthoFrame n where
  E i := Pi.single i.castSucc.castSucc 1
  eSpace := Pi.single (Fin.last n).castSucc 1
  eTime := Pi.single (Fin.last (n + 1)) 1
  E_orthonormal i j := by
    rw [lorentzInner_def, signedInner_pi_single]
    by_cases hij : i = j
    · subst hij; simp [lorentzSign_castSucc]
    · have hij' : i.castSucc.castSucc ≠ j.castSucc.castSucc := fun h ↦
        hij (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
      simp [hij, hij']
  eSpace_norm := by rw [lorentzInner_def, signedInner_pi_single]; simp [lorentzSign_castSucc]
  eTime_norm := by rw [lorentzInner_def, signedInner_pi_single]; simp [lorentzSign_last]
  eSpace_inner_time := by
    rw [lorentzInner_def, signedInner_pi_single]; simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  eSpace_inner_E i := by
    rw [lorentzInner_def, signedInner_pi_single]
    simp [Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last i).symm]
  eTime_inner_E i := by
    rw [lorentzInner_def, signedInner_pi_single]; simp [Fin.ne_of_gt (Fin.castSucc_lt_last _)]

/-- Standard asymptotic orthonormal frame in `E_1^{n+2}` obtained from `stdPseudoOrthoFrame n`.
-/
noncomputable def stdAsymptoticOrthoFrame (n : ℕ) : AsymptoticOrthoFrame n :=
  (stdPseudoOrthoFrame n).toAsymptotic

namespace AsymptoticOrthoFrame

variable {n : ℕ} (F : AsymptoticOrthoFrame n)

@[simp] theorem y_inner_x : lorentzInner n F.y F.x = 1 :=
  (lorentzInner_comm n F.y F.x).trans F.x_inner_y

@[simp] theorem V_inner_x (i : Fin n) : lorentzInner n (F.V i) F.x = 0 :=
  (lorentzInner_comm n (F.V i) F.x).trans (F.x_inner_V i)

@[simp] theorem V_inner_y (i : Fin n) : lorentzInner n (F.V i) F.y = 0 :=
  (lorentzInner_comm n (F.V i) F.y).trans (F.y_inner_V i)

@[simp] theorem V_inner_self (i : Fin n) : lorentzInner n (F.V i) (F.V i) = 1 := by
  simpa using F.V_orthonormal i i

theorem V_inner_of_ne {i j : Fin n} (hij : i ≠ j) : lorentzInner n (F.V i) (F.V j) = 0 := by
  simpa [hij] using F.V_orthonormal i j

theorem x_ne_zero : F.x ≠ 0 := by
  intro h0; have hxy := F.x_inner_y; rw [h0, lorentzInner_zero_left] at hxy; norm_num at hxy

theorem y_ne_zero : F.y ≠ 0 := by
  intro h0; have hxy := F.x_inner_y; rw [h0, lorentzInner_zero_right] at hxy; norm_num at hxy

theorem isNull_x : (lorentzBilin n).IsNull F.x :=
  (isNull_lorentzBilin_iff n F.x).mpr ⟨F.x_null, F.x_ne_zero⟩

theorem isNull_y : (lorentzBilin n).IsNull F.y :=
  (isNull_lorentzBilin_iff n F.y).mpr ⟨F.y_null, F.y_ne_zero⟩

theorem isSpacelike_V (i : Fin n) : (lorentzBilin n).IsSpacelike (F.V i) :=
  (isSpacelike_lorentzBilin_iff n (F.V i)).mpr (Or.inl (F.V_inner_self i ▸ one_pos))

theorem coeff_x (a b : ℝ) (c : Fin n → ℝ) :
    lorentzInner n (a • F.x + b • F.y + ∑ i : Fin n, c i • F.V i) F.y = a := by
  rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
    lorentzInner_smul_left, lorentzInner_sum_left, F.x_inner_y, F.y_null]
  simp [lorentzInner_smul_left, F.V_inner_y]

theorem coeff_y (a b : ℝ) (c : Fin n → ℝ) :
    lorentzInner n (a • F.x + b • F.y + ∑ i : Fin n, c i • F.V i) F.x = b := by
  rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
    lorentzInner_smul_left, lorentzInner_sum_left, F.x_null, F.y_inner_x]
  simp [lorentzInner_smul_left, F.V_inner_x]

theorem coeff_V (a b : ℝ) (c : Fin n → ℝ) (j : Fin n) :
    lorentzInner n (a • F.x + b • F.y + ∑ i : Fin n, c i • F.V i) (F.V j) = c j := by
  rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
    lorentzInner_smul_left, lorentzInner_sum_left, F.x_inner_V j, F.y_inner_V j,
    mul_zero, mul_zero, zero_add, zero_add, Finset.sum_eq_single j]
  · rw [lorentzInner_smul_left, F.V_inner_self j, mul_one]
  · intro i _ hij; rw [lorentzInner_smul_left, F.V_inner_of_ne hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem eq_zero_of_linear_comb_eq_zero {a b : ℝ} {c : Fin n → ℝ}
    (h : a • F.x + b • F.y + ∑ i : Fin n, c i • F.V i = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, funext fun j ↦ ?_⟩
  · simpa [F.coeff_x a b c] using congrArg (fun w ↦ lorentzInner n w F.y) h
  · simpa [F.coeff_y a b c] using congrArg (fun w ↦ lorentzInner n w F.x) h
  · simpa [F.coeff_V a b c j] using congrArg (fun w ↦ lorentzInner n w (F.V j)) h

/-- **Asymptotic frame expansion**: every vector `W ∈ E_1^{n+2}` expands uniquely in `F`. -/
theorem decomp (W : Fin (n + 2) → ℝ) :
    W = lorentzInner n W F.y • F.x + lorentzInner n W F.x • F.y +
      ∑ i : Fin n, lorentzInner n W (F.V i) • F.V i := by
  let W₀ := lorentzInner n W F.y • F.x + lorentzInner n W F.x • F.y +
    ∑ i : Fin n, lorentzInner n W (F.V i) • F.V i
  have hWx : lorentzInner n (W - W₀) F.x = 0 := by rw [lorentzInner_sub_left, F.coeff_y, sub_self]
  have hWy : lorentzInner n (W - W₀) F.y = 0 := by rw [lorentzInner_sub_left, F.coeff_x, sub_self]
  have hWV : ∀ j, lorentzInner n (W - W₀) (F.V j) = 0 := fun j ↦ by
    rw [lorentzInner_sub_left, F.coeff_V, sub_self]
  have hframe : ∀ k : Fin (n + 2), lorentzInner n (W - W₀) (F.toPseudo.toFrameVec k) = 0 := by
    intro k; cases k using Fin.lastCases with
    | last =>
      simp only [PseudoOrthoFrame.toFrameVec_last]
      change lorentzInner n (W - W₀) ((Real.sqrt 2)⁻¹ • (F.x - F.y)) = 0
      rw [lorentzInner_smul_right, lorentzInner_sub_right, hWx, hWy, sub_zero, mul_zero]
    | cast k' => cases k' using Fin.lastCases with
      | last =>
        simp only [PseudoOrthoFrame.toFrameVec_castSucc_last]
        change lorentzInner n (W - W₀) ((Real.sqrt 2)⁻¹ • (F.x + F.y)) = 0
        rw [lorentzInner_smul_right, lorentzInner_add_right, hWx, hWy, add_zero, mul_zero]
      | cast j => simp only [PseudoOrthoFrame.toFrameVec_castSucc_castSucc]; exact hWV j
  have htop : Submodule.span ℝ (Set.range F.toPseudo.toFrameVec) = ⊤ :=
    (linearIndependent_of_isPseudoOrthonormalFrame F.toPseudo.isPseudoOrthonormalFrame
      ).span_eq_top_of_card_eq_finrank (by simp)
  have horth : ∀ u : Fin (n + 2) → ℝ, lorentzInner n (W - W₀) u = 0 := fun u ↦ by
    have hu : u ∈ Submodule.span ℝ (Set.range F.toPseudo.toFrameVec) := by rw [htop]; trivial
    refine Submodule.span_induction ?_ (lorentzInner_zero_right n _) ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩; exact hframe k
    · intro u₁ u₂ _ _ h₁ h₂; rw [lorentzInner_add_right, h₁, h₂, add_zero]
    · intro c u₁ _ h₁; rw [lorentzInner_smul_right, h₁, mul_zero]
  exact sub_eq_zero.mp (eq_zero_of_forall_signedInner (isCausalSignVec_lorentzSign n) horth)

theorem inner_eq (W Z : Fin (n + 2) → ℝ) :
    lorentzInner n W Z =
      lorentzInner n W F.y * lorentzInner n Z F.x +
        lorentzInner n W F.x * lorentzInner n Z F.y +
        ∑ i : Fin n, lorentzInner n W (F.V i) * lorentzInner n Z (F.V i) := by
  conv_lhs => rw [F.decomp W]
  rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
    lorentzInner_smul_left, lorentzInner_sum_left, lorentzInner_comm n F.x Z,
    lorentzInner_comm n F.y Z]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lorentzInner_smul_left, lorentzInner_comm n (F.V i) Z]

theorem normSq_eq (W : Fin (n + 2) → ℝ) :
    lorentzInner n W W =
      2 * lorentzInner n W F.x * lorentzInner n W F.y +
        ∑ i : Fin n, lorentzInner n W (F.V i) ^ 2 := by
  rw [F.inner_eq W W, show ∑ i : Fin n, lorentzInner n W (F.V i) * lorentzInner n W (F.V i) =
    ∑ i : Fin n, lorentzInner n W (F.V i) ^ 2 from Finset.sum_congr rfl fun _ _ ↦ (sq _).symm]
  ring

/-- The spacelike normal subspace `V^{n-1} = span {V₁, ..., V_{n-1}}` of `F` when `1 ≤ n`. -/
def spacelikeNormalSubspace (hn : 1 ≤ n) : Submodule ℝ (Fin (n + 2) → ℝ) :=
  Submodule.span ℝ (F.V '' {i : Fin n | i ≠ ⟨0, hn⟩})

/-- Orthogonality characterization `w ∈ V^{n-1} ↔ ⟨w, x⟩ = 0 ∧ ⟨w, y⟩ = 0 ∧ ⟨w, V₀⟩ = 0`. -/
theorem mem_spacelikeNormalSubspace_iff_ortho (hn : 1 ≤ n) (w : Fin (n + 2) → ℝ) :
    w ∈ F.spacelikeNormalSubspace hn ↔
      lorentzInner n w F.x = 0 ∧ lorentzInner n w F.y = 0 ∧
        lorentzInner n w (F.V ⟨0, hn⟩) = 0 := by
  constructor
  · intro hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩; exact ⟨F.V_inner_x i, F.V_inner_y i, F.V_inner_of_ne hi⟩
    · exact ⟨lorentzInner_zero_left n F.x, lorentzInner_zero_left n F.y,
        lorentzInner_zero_left n (F.V ⟨0, hn⟩)⟩
    · rintro u v _ _ ⟨hux, huy, hu0⟩ ⟨hvx, hvy, hv0⟩
      exact ⟨by rw [lorentzInner_add_left, hux, hvx, add_zero],
        by rw [lorentzInner_add_left, huy, hvy, add_zero],
        by rw [lorentzInner_add_left, hu0, hv0, add_zero]⟩
    · rintro c u _ ⟨hux, huy, hu0⟩
      exact ⟨by rw [lorentzInner_smul_left, hux, mul_zero],
        by rw [lorentzInner_smul_left, huy, mul_zero],
        by rw [lorentzInner_smul_left, hu0, mul_zero]⟩
  · rintro ⟨hwx, hwy, hw0⟩
    rw [F.decomp w, hwx, hwy, zero_smul, zero_smul, add_zero, zero_add]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; rw [hw0, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem isSpacelikeSubspace_spacelikeNormalSubspace (hn : 1 ≤ n) :
    IsSpacelikeSubspace (lorentzBilin n) (F.spacelikeNormalSubspace hn) := by
  intro w hw hw0
  obtain ⟨hwx, hwy, _⟩ := (F.mem_spacelikeNormalSubspace_iff_ortho hn w).mp hw
  change 0 < lorentzInner n w w
  rw [F.normSq_eq w, hwx, hwy]; simp only [mul_zero, zero_add]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (fun hsum ↦ hw0 ?_)
  have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (lorentzInner n w (F.V i)))
    |>.mp hsum.symm
  rw [F.decomp w, hwx, hwy, zero_smul, zero_smul, add_zero, zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)), zero_smul]

theorem sup_spacelikeNormalSubspace_eq_top (hn : 1 ≤ n) :
    Submodule.span ℝ {F.x, F.y, F.V ⟨0, hn⟩} ⊔ F.spacelikeNormalSubspace hn = ⊤ := by
  rw [Submodule.eq_top_iff']; intro w
  let p := lorentzInner n w F.y • F.x + lorentzInner n w F.x • F.y +
    lorentzInner n w (F.V ⟨0, hn⟩) • F.V ⟨0, hn⟩
  have hp : p ∈ Submodule.span ℝ {F.x, F.y, F.V ⟨0, hn⟩} :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hpx : lorentzInner n p F.x = lorentzInner n w F.x := by
    dsimp [p]
    rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_left, F.x_null, F.y_inner_x, F.V_inner_x]
    ring
  have hpy : lorentzInner n p F.y = lorentzInner n w F.y := by
    dsimp [p]
    rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_left, F.x_inner_y, F.y_null, F.V_inner_y]
    ring
  have hp0 : lorentzInner n p (F.V ⟨0, hn⟩) = lorentzInner n w (F.V ⟨0, hn⟩) := by
    dsimp [p]
    rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_left, F.x_inner_V, F.y_inner_V, F.V_inner_self]
    ring
  have hq : w - p ∈ F.spacelikeNormalSubspace hn :=
    (F.mem_spacelikeNormalSubspace_iff_ortho hn (w - p)).mpr
      ⟨by rw [lorentzInner_sub_left, hpx, sub_self],
       by rw [lorentzInner_sub_left, hpy, sub_self],
       by rw [lorentzInner_sub_left, hp0, sub_self]⟩
  rw [← add_sub_cancel p w]
  exact Submodule.add_mem_sup hp hq

end AsymptoticOrthoFrame

/-- **Existence and uniqueness of the transversal null vector**: given nonzero `x ∈ lightlikeCone
n` and orthonormal spacelike `V : Fin n → Fin (n + 2) → ℝ` orthogonal to `x`, there is a unique
null vector `y` with `⟨x, y⟩ = 1` and `∀ i, ⟨y, Vᵢ⟩ = 0`. -/
theorem existsUnique_transversalNull {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : x ∈ lightlikeCone n)
    (hx0 : x ≠ 0) (V : Fin n → Fin (n + 2) → ℝ) (hxV : ∀ i : Fin n, lorentzInner n x (V i) = 0)
    (hVV : ∀ i j : Fin n, lorentzInner n (V i) (V j) = if i = j then 1 else 0) :
    ∃! y : Fin (n + 2) → ℝ, lorentzInner n y y = 0 ∧ lorentzInner n x y = 1 ∧
      ∀ i : Fin n, lorentzInner n y (V i) = 0 := by
  have hex_u0 : ∃ u₀ : Fin (n + 2) → ℝ, lorentzInner n x u₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 ((nondegenerate_lorentzBilin n).1 x hall)
  obtain ⟨u₀, hu₀⟩ := hex_u0
  let u₁ : Fin (n + 2) → ℝ := (lorentzInner n x u₀)⁻¹ • u₀
  have hxu₁ : lorentzInner n x u₁ = 1 := by
    dsimp [u₁]; rw [lorentzInner_smul_right, inv_mul_cancel₀ hu₀]
  let u : Fin (n + 2) → ℝ := u₁ - ∑ i : Fin n, lorentzInner n u₁ (V i) • V i
  have hxu : lorentzInner n x u = 1 := by
    dsimp [u]; rw [lorentzInner_sub_right, lorentzInner_sum_right, hxu₁]
    simp [lorentzInner_smul_right, hxV]
  have huV : ∀ j : Fin n, lorentzInner n u (V j) = 0 := fun j ↦ by
    dsimp [u]; rw [lorentzInner_sub_left, lorentzInner_sum_left, Finset.sum_eq_single j]
    · rw [lorentzInner_smul_left _ (lorentzInner n u₁ (V j)),
        show lorentzInner n (V j) (V j) = 1 from by simpa using hVV j j, mul_one, sub_self]
    · intro i _ hij
      rw [lorentzInner_smul_left, show lorentzInner n (V i) (V j) = 0 from by
        simpa [hij] using hVV i j, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let y : Fin (n + 2) → ℝ := u - (lorentzInner n u u / 2) • x
  have hxx : lorentzInner n x x = 0 := mem_lightlikeCone_iff.mp hx
  have hyy : lorentzInner n y y = 0 := by
    dsimp [y]; rw [lorentzInner_sub_smul_right_self, lorentzInner_comm n u x, hxu, hxx]; ring
  have hxy : lorentzInner n x y = 1 := by
    dsimp [y]; rw [lorentzInner_sub_right, lorentzInner_smul_right, hxu, hxx, mul_zero, sub_zero]
  have hyV : ∀ j : Fin n, lorentzInner n y (V j) = 0 := fun j ↦ by
    dsimp [y]; rw [lorentzInner_sub_left, lorentzInner_smul_left, huV j, hxV j, mul_zero, sub_zero]
  refine ⟨y, ⟨hyy, hxy, hyV⟩, ?_⟩
  rintro y' ⟨hy'y', hxy', hy'V⟩
  let F : AsymptoticOrthoFrame n :=
    { x := x, y := y, V := V, x_null := hxx, y_null := hyy, x_inner_y := hxy, x_inner_V := hxV,
      y_inner_V := fun i ↦ (lorentzInner_comm n y (V i)).symm ▸ hyV i, V_orthonormal := hVV }
  have hy'x : lorentzInner n y' x = 1 := (lorentzInner_comm n y' x).trans hxy'
  have hy'_eq : y' = lorentzInner n y' y • x + y := by
    simpa [F, hy'x, hy'V] using F.decomp y'
  have hy'y_sq : lorentzInner n y' y' = 2 * lorentzInner n y' y := by
    conv_lhs => rw [hy'_eq]
    simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, hxx, hyy, lorentzInner_comm n y x, hxy]
    ring
  have hy'y0 : lorentzInner n y' y = 0 := by linarith
  rw [hy'_eq, hy'y0, zero_smul, zero_add]

end AsymptoticAndPseudoFrames

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Causal subspace separation witness in `E_1^2`. -/
theorem exists_causal_subspace_separation :
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsSpacelikeSubspace (lorentzBilin 0) S ∧
      ¬ IsTimelikeSubspace (lorentzBilin 0) S ∧ ¬ IsDegenerateSubspace (lorentzBilin 0) S) ∧
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsTimelikeSubspace (lorentzBilin 0) S ∧
      ¬ IsSpacelikeSubspace (lorentzBilin 0) S ∧ ¬ IsDegenerateSubspace (lorentzBilin 0) S) ∧
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsDegenerateSubspace (lorentzBilin 0) S ∧
      ¬ IsSpacelikeSubspace (lorentzBilin 0) S ∧ ¬ IsTimelikeSubspace (lorentzBilin 0) S) := by
  let S_sp : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 0]}
  have hS_sp : IsSpacelikeSubspace (lorentzBilin 0) S_sp := fun v hv hv0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := fun h ↦ hv0 (by simp [h])
    change 0 < lorentzInner 0 (c • ![1, 0]) (c • ![1, 0])
    simpa [lorentzInner_apply] using mul_self_pos.mpr hc
  let S_tm : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![0, 1]}
  have hS_tm_sep : ∀ v ∈ S_tm, lorentzInner 0 v ![0, 1] = 0 → v = 0 := fun v hv h0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hnorm : lorentzInner 0 ![0, 1] ![0, 1] = -1 := by
      rw [lorentzInner_apply, Fin.sum_univ_one]; norm_num [Fin.last]
    rw [lorentzInner_smul_left, hnorm] at h0
    have hc : c = 0 := by linarith
    simp [hc]
  have hS_tm : IsTimelikeSubspace (lorentzBilin 0) S_tm := by
    refine ⟨⟨?_, ?_⟩, ![0, 1], Submodule.subset_span (Set.mem_singleton _), ?_⟩
    · intro ⟨v, hv⟩ hperp
      exact Subtype.ext (hS_tm_sep v hv (hperp ⟨![0, 1],
        Submodule.subset_span (Set.mem_singleton _)⟩))
    · intro ⟨v, hv⟩ hperp
      refine Subtype.ext (hS_tm_sep v hv ?_)
      rw [lorentzInner_comm]
      exact hperp ⟨![0, 1], Submodule.subset_span (Set.mem_singleton _)⟩
    · change lorentzInner 0 ![0, 1] ![0, 1] < 0; simp [lorentzInner_apply]
  let S_deg : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 1]}
  have hS_deg : IsDegenerateSubspace (lorentzBilin 0) S_deg := by
    rw [isDegenerateSubspace_iff]; intro hnd
    have hmem : ![1, 1] ∈ S_deg := Submodule.subset_span (Set.mem_singleton _)
    have hsub : (⟨![1, 1], hmem⟩ : S_deg) = 0 := hnd.1 ⟨![1, 1], hmem⟩ fun ⟨w, hw⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change lorentzInner 0 ![1, 1] (c • ![1, 1]) = 0; simp [lorentzInner_apply]
    have h0 := congrFun (congrArg Subtype.val hsub) 0; norm_num at h0
  refine ⟨⟨S_sp, hS_sp, hS_sp.not_isTimelikeSubspace,
      hS_sp.not_isDegenerateSubspace (isSymm_lorentzBilin 0)⟩,
    ⟨S_tm, hS_tm, fun hs ↦ hs.not_isTimelikeSubspace hS_tm, hS_tm.not_isDegenerateSubspace⟩,
    ⟨S_deg, hS_deg, fun hs ↦ hs.not_isDegenerateSubspace (isSymm_lorentzBilin 0) hS_deg,
      fun ht ↦ ht.not_isDegenerateSubspace hS_deg⟩⟩

/-- Positive and negative membership witnesses for `PseudoEuclidean.pseudoNullCone`. -/
theorem exists_mem_and_not_mem_pseudoNullCone :
    ∃ (c x y : Fin 2 → ℝ), x ≠ c ∧ x ∈ pseudoNullCone 2 1 c ∧ y ∉ pseudoNullCone 2 1 c := by
  refine ⟨![1, 0], ![2, 1], ![2, 0], ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · simp [mem_pseudoNullCone_iff, pseudoEuclideanInner_apply, Fin.sum_univ_two]; norm_num
  · simp [mem_pseudoNullCone_iff, pseudoEuclideanInner_apply, Fin.sum_univ_two]; norm_num

/-- Positive and negative membership witnesses for `PseudoEuclidean.lightlikeCone n`. -/
theorem exists_ne_zero_mem_and_not_mem_lightlikeCone (n : ℕ) :
    (∃ x : Fin (n + 2) → ℝ, x ≠ 0 ∧ x ∈ lightlikeCone n) ∧
      (∃ y : Fin (n + 2) → ℝ, y ∉ lightlikeCone n) := by
  refine ⟨⟨Pi.single (Fin.last n).castSucc 1 + Pi.single (Fin.last (n + 1)) 1, ?_, ?_⟩,
    ⟨Pi.single (Fin.last (n + 1)) 1, ?_⟩⟩
  · intro h; have hlast := congrFun h (Fin.last (n + 1))
    simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)] at hlast
  · rw [mem_lightlikeCone_iff, lorentzInner_add_left, lorentzInner_add_right,
      lorentzInner_add_right]
    simp only [lorentzInner_def, signedInner_pi_single]
    simp [Fin.ne_of_lt (Fin.castSucc_lt_last _), Fin.ne_of_gt (Fin.castSucc_lt_last _)]
  · rw [mem_lightlikeCone_iff, lorentzInner_def, signedInner_pi_single]; simp

/-- Non-vacuity witness for `PseudoEuclidean.PseudoOrthoFrame n`. -/
theorem exists_pseudoOrthoFrame (n : ℕ) : Nonempty (PseudoOrthoFrame n) :=
  ⟨stdPseudoOrthoFrame n⟩

/-- Non-vacuity and distinctness witness for `PseudoEuclidean.AsymptoticOrthoFrame n`. -/
theorem exists_asymptoticOrthoFrame (n : ℕ) :
    ∃ F : AsymptoticOrthoFrame n, F.x ≠ 0 ∧ F.y ≠ 0 ∧ F.x ≠ F.y := by
  let F := stdAsymptoticOrthoFrame n
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h0; have hxy := F.x_inner_y; rw [h0, lorentzInner_zero_left] at hxy; norm_num at hxy
  · intro h0; have hxy := F.x_inner_y; rw [h0, lorentzInner_zero_right] at hxy; norm_num at hxy
  · intro hxy; have h1 := F.x_inner_y; rw [← hxy, F.x_null] at h1; norm_num at h1

end Witnesses

end PseudoEuclidean
