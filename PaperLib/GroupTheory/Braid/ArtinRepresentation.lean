module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Tactic.Group

/-!
# Artin's Classical Free-Group Representation of the Braid Group

This module constructs Emil Artin's classical representation
`TauCeti.BraidGroup.artinRep : BraidGroup n →* MulAut (FreeGroup (Fin n))` of the `n`-strand braid
group by automorphisms of the free group on `n` generators, sending each elementary braid `sigma i`
to `x_i ↦ x_i * x_{i+1} * x_i⁻¹`, `x_{i+1} ↦ x_i`, and `x_k ↦ x_k` for `k ≠ i, i + 1`. Building
on `TauCeti.BraidGroup`, it establishes:

1. **Uniform strand inclusion (`castSuccHom`)**: a uniform homomorphism
   `BraidGroup n →* BraidGroup (n + 1)` extending `TauCeti.BraidGroup.strandIncl` down to `n = 0`,
   together with permutation compatibility, pure-braid preservation, and exponent-sum invariance.
2. **Artin's representation (`artinRep`)**: elementary Artin automorphisms `artinAut`, braid and
   distant commutation relations, `artinRep`, and explicit generator evaluations.
3. **Strand-inclusion equivariance, boundary monodromy, and inner-automorphism purity**:
   strand-inclusion equivariance `artinRep_castSuccHom_map_castSucc`, the ordered total generator
   product `orderedGenProd` with its reduced word `toWord_orderedGenProd` and monodromy invariance
   `artinRep_orderedGenProd`, basis-permutation conjugacy `exists_conj_artinRep_of`, and the
   inner-automorphism purity criterion `mem_pureSubgroup_of_artinRep_eq_conj`.

## Main declarations

- `TauCeti.BraidGroup.castSuccHom`, `TauCeti.BraidGroup.castSuccHom_succ`: uniform `n → n + 1`
  strand inclusion coinciding with `TauCeti.BraidGroup.strandIncl` on `m + 1` strands.
- `TauCeti.BraidGroup.artinGen`, `TauCeti.BraidGroup.artinInvGen`, `TauCeti.BraidGroup.artinAut`,
  `TauCeti.BraidGroup.artinRep`: classical Artin generator automorphisms and free-group
  representation of `BraidGroup n`.
- `TauCeti.BraidGroup.orderedGenProd`, `TauCeti.BraidGroup.toWord_orderedGenProd`,
  `TauCeti.BraidGroup.artinRep_orderedGenProd`: ordered boundary monodromy word and its braid
  invariance.
- `TauCeti.BraidGroup.artinRep_castSuccHom_map_castSucc`,
  `TauCeti.BraidGroup.artinRep_castSuccHom_of_last`,
  `TauCeti.BraidGroup.exists_conj_artinRep_of`,
  `TauCeti.BraidGroup.mem_pureSubgroup_of_artinRep_eq_conj`: strand-inclusion equivariance,
  basis-permutation conjugacy, and purity of inner-automorphism braids.

## References

* Haru Negami, *Hecke algebra representations from the Katz-Long-Moody construction*,
  arXiv:2608.01727 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.BraidGroup

/-! ### 1. Uniform Strand Inclusion (`n → n + 1`) -/

section CastSuccHom

/-- Uniform strand-inclusion homomorphism `BraidGroup n →* BraidGroup (n + 1)` adding an uncrossed
top strand for every `n : ℕ`. For `n = m + 1` this coincides with `TauCeti.BraidGroup.strandIncl`
(`castSuccHom_succ`), while at `n = 0` both `BraidGroup 0` and `BraidGroup 1` are trivial. -/
def castSuccHom (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  lift (fun i : Fin (n - 1) ↦ sigma ⟨i.val, by omega⟩)
    (fun h ↦ sigma_mul_sigma_comm (by simpa using h))
    (fun h ↦ sigma_braid (by simpa using h))

/-- Definitional formula for `castSuccHom n` via `BraidGroup.lift`. -/
lemma castSuccHom_def (n : ℕ) :
    castSuccHom n =
      lift (fun i : Fin (n - 1) ↦ sigma ⟨i.val, by omega⟩)
        (fun h ↦ sigma_mul_sigma_comm (by simpa using h))
        (fun h ↦ sigma_braid (by simpa using h)) :=
  (rfl)

/-- Evaluating `castSuccHom n` on an elementary braid `sigma i` preserves the crossing index. -/
lemma castSuccHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    castSuccHom n (sigma i) = sigma ⟨i.val, by omega⟩ := by
  rw [castSuccHom_def, lift_sigma]

/-- On `m + 1` strands, `castSuccHom (m + 1)` coincides with `TauCeti.BraidGroup.strandIncl`. -/
@[simp, grind =]
theorem castSuccHom_succ (m : ℕ) : castSuccHom (m + 1) = strandIncl :=
  hom_ext fun i ↦ by rw [castSuccHom_sigma, strandIncl_sigma]; rfl

/-- At `n = 0`, `castSuccHom 0` sends every braid to `1`. -/
@[simp, grind =]
lemma castSuccHom_zero_apply (b : BraidGroup 0) : castSuccHom 0 b = 1 :=
  eq_one_of_le_one le_rfl _

/-- Under `castSuccHom n`, the underlying permutation acts on old strands via `Fin.castSucc`. -/
@[simp, grind =]
theorem permHom_castSuccHom_castSucc {n : ℕ} (b : BraidGroup n) (i : Fin n) :
    permHom (n + 1) (castSuccHom n b) i.castSucc = (permHom n b i).castSucc := by
  cases n with
  | zero => exact i.elim0
  | succ m => rw [castSuccHom_succ, permHom_strandIncl_castSucc]

/-- Under `castSuccHom n`, the newly added top strand `Fin.last n` is fixed by `permHom`. -/
@[simp, grind =]
theorem permHom_castSuccHom_last {n : ℕ} (b : BraidGroup n) :
    permHom (n + 1) (castSuccHom n b) (Fin.last n) = Fin.last n := by
  cases n with
  | zero =>
    rw [castSuccHom_zero_apply, map_one, Equiv.Perm.one_apply]
  | succ m =>
    rw [castSuccHom_succ, permHom_strandIncl_last]

/-- A braid `b : BraidGroup n` is pure if and only if `castSuccHom n b` is pure in
`BraidGroup (n + 1)`. -/
@[grind =]
theorem mem_pureSubgroup_castSuccHom_iff {n : ℕ} (b : BraidGroup n) :
    castSuccHom n b ∈ pureSubgroup (n + 1) ↔ b ∈ pureSubgroup n := by
  simp only [mem_pureSubgroup, Equiv.Perm.ext_iff, Equiv.Perm.one_apply]
  refine ⟨fun h i ↦ Fin.castSucc_inj.mp ?_, fun h k ↦ ?_⟩
  · rw [← permHom_castSuccHom_castSucc, h]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · exact permHom_castSuccHom_last b
    · rw [permHom_castSuccHom_castSucc, h]

/-- Uniform strand inclusion preserves the Artin exponent sum for every `n : ℕ`. -/
theorem exponentSum_castSuccHom {n : ℕ} (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (castSuccHom n b) = ArtinGroup.exponentSum _ b := by
  cases n with
  | zero =>
    rw [eq_one_of_le_one (Nat.zero_le 1) b, map_one, map_one]
  | succ m =>
    rw [castSuccHom_succ, exponentSum_strandIncl]

end CastSuccHom

/-! ### 2. Classical Artin Generator Automorphisms and Free-Group Representation -/

section ArtinRep

/-- Action of the `i`-th classical Artin generator `sigma i` on the standard free basis of
`FreeGroup (Fin n)`, sending `strand i ↦ x_i * x_{i+1} * x_i⁻¹`, `strandSucc i ↦ x_i`, and fixing
all other basis generators. -/
def artinGen {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : FreeGroup (Fin n) :=
  if k = strand i then
    FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) * (FreeGroup.of (strand i))⁻¹
  else if k = strandSucc i then
    FreeGroup.of (strand i)
  else
    FreeGroup.of k

/-- Definitional piecewise formula for `artinGen i k`. -/
lemma artinGen_def {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    artinGen i k =
      if k = strand i then
        FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) * (FreeGroup.of (strand i))⁻¹
      else if k = strandSucc i then
        FreeGroup.of (strand i)
      else
        FreeGroup.of k :=
  (rfl)

/-- Value of `artinGen i` at `strand i`. -/
@[simp, grind =]
lemma artinGen_strand {n : ℕ} (i : Fin (n - 1)) :
    artinGen i (strand i) =
      FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) * (FreeGroup.of (strand i))⁻¹ := by
  simp only [artinGen_def, ↓reduceIte]

/-- Value of `artinGen i` at `strandSucc i`. -/
@[simp, grind =]
lemma artinGen_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    artinGen i (strandSucc i) = FreeGroup.of (strand i) := by
  simp only [artinGen_def, (strand_ne_strandSucc i).symm, ↓reduceIte]

/-- `artinGen i` fixes every basis index `k` distinct from `strand i` and `strandSucc i`. -/
@[simp, grind =]
lemma artinGen_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    artinGen i k = FreeGroup.of k := by
  simp only [artinGen_def, hk₁, hk₂, ↓reduceIte]

/-- Action of the inverse Artin generator `(sigma i)⁻¹` on the standard free basis of
`FreeGroup (Fin n)`, sending `strand i ↦ x_{i+1}`, `strandSucc i ↦ x_{i+1}⁻¹ * x_i * x_{i+1}`, and
fixing all other basis generators. -/
def artinInvGen {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : FreeGroup (Fin n) :=
  if k = strand i then
    FreeGroup.of (strandSucc i)
  else if k = strandSucc i then
    (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i)
  else
    FreeGroup.of k

/-- Definitional piecewise formula for `artinInvGen i k`. -/
lemma artinInvGen_def {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    artinInvGen i k =
      if k = strand i then
        FreeGroup.of (strandSucc i)
      else if k = strandSucc i then
        (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i)
      else
        FreeGroup.of k :=
  (rfl)

/-- Value of `artinInvGen i` at `strand i`. -/
@[simp, grind =]
lemma artinInvGen_strand {n : ℕ} (i : Fin (n - 1)) :
    artinInvGen i (strand i) = FreeGroup.of (strandSucc i) := by
  simp only [artinInvGen_def, ↓reduceIte]

/-- Value of `artinInvGen i` at `strandSucc i`. -/
@[simp, grind =]
lemma artinInvGen_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    artinInvGen i (strandSucc i) =
      (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) := by
  simp only [artinInvGen_def, (strand_ne_strandSucc i).symm, ↓reduceIte]

/-- `artinInvGen i` fixes every basis index `k` distinct from `strand i` and `strandSucc i`. -/
@[simp, grind =]
lemma artinInvGen_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    artinInvGen i k = FreeGroup.of k := by
  simp only [artinInvGen_def, hk₁, hk₂, ↓reduceIte]

private lemma lift_artinInvGen_comp_lift_artinGen {n : ℕ} (i : Fin (n - 1)) :
    (FreeGroup.lift (artinInvGen i)).comp (FreeGroup.lift (artinGen i)) = MonoidHom.id _ := by
  ext k
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
  by_cases hk₁ : k = strand i
  · subst hk₁
    simp only [artinGen_strand, map_mul, map_inv, FreeGroup.lift_apply_of, artinInvGen_strand,
      artinInvGen_strandSucc]
    group
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂
      simp only [artinGen_strandSucc, FreeGroup.lift_apply_of, artinInvGen_strand]
    · simp only [artinGen_of_ne i hk₁ hk₂, FreeGroup.lift_apply_of, artinInvGen_of_ne i hk₁ hk₂]

private lemma lift_artinGen_comp_lift_artinInvGen {n : ℕ} (i : Fin (n - 1)) :
    (FreeGroup.lift (artinGen i)).comp (FreeGroup.lift (artinInvGen i)) = MonoidHom.id _ := by
  ext k
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
  by_cases hk₁ : k = strand i
  · subst hk₁
    simp only [artinInvGen_strand, FreeGroup.lift_apply_of, artinGen_strandSucc]
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂
      simp only [artinInvGen_strandSucc, map_mul, map_inv, FreeGroup.lift_apply_of,
        artinGen_strandSucc, artinGen_strand]
      group
    · simp only [artinInvGen_of_ne i hk₁ hk₂, FreeGroup.lift_apply_of, artinGen_of_ne i hk₁ hk₂]

/-- The classical Artin automorphism of `FreeGroup (Fin n)` associated to crossing index
`i : Fin (n - 1)`. -/
def artinAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (artinGen i)) (FreeGroup.lift (artinInvGen i))
    (lift_artinInvGen_comp_lift_artinGen i)
    (lift_artinGen_comp_lift_artinInvGen i)

/-- Definitional formula for `artinAut i` via `FreeGroup.lift (artinGen i)`. -/
lemma artinAut_def {n : ℕ} (i : Fin (n - 1)) (w : FreeGroup (Fin n)) :
    artinAut i w = FreeGroup.lift (artinGen i) w :=
  (rfl)

/-- Definitional formula for `(artinAut i).symm` via `FreeGroup.lift (artinInvGen i)`. -/
lemma artinAut_symm_def {n : ℕ} (i : Fin (n - 1)) (w : FreeGroup (Fin n)) :
    (artinAut i).symm w = FreeGroup.lift (artinInvGen i) w :=
  (rfl)

/-- Evaluating `artinAut i` on a free generator `FreeGroup.of k` gives `artinGen i k`. -/
@[simp, grind =]
lemma artinAut_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    artinAut i (FreeGroup.of k) = artinGen i k := by
  rw [artinAut_def, FreeGroup.lift_apply_of]

/-- Evaluating `(artinAut i).symm` on a free generator `FreeGroup.of k` gives
`artinInvGen i k`. -/
@[simp, grind =]
lemma artinAut_symm_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    (artinAut i).symm (FreeGroup.of k) = artinInvGen i k := by
  rw [artinAut_symm_def, FreeGroup.lift_apply_of]

private lemma artinAut_comm_of_add_two_le {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j) :
    artinAut i * artinAut j = artinAut j * artinAut i := by
  apply MulEquiv.toMonoidHom_injective
  ext k
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  have hij1 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij2 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hij3 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij4 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  by_cases hk1 : k = strand i
  · subst hk1
    simp only [artinAut_of, artinGen_strand, map_mul, map_inv,
      artinGen_of_ne j hij1 hij2, artinGen_of_ne j hij3 hij4]
  · by_cases hk2 : k = strandSucc i
    · subst hk2
      simp only [artinAut_of, artinGen_of_ne j hij3 hij4, artinGen_strandSucc,
        artinGen_of_ne j hij1 hij2]
    · by_cases hk3 : k = strand j
      · subst hk3
        simp only [artinAut_of, artinGen_strand, map_mul, map_inv, artinAut_of,
          artinGen_of_ne i hij1.symm hij3.symm, artinGen_of_ne i hij2.symm hij4.symm]
      · by_cases hk4 : k = strandSucc j
        · subst hk4
          simp only [artinAut_of, artinGen_strandSucc, artinGen_of_ne i hij2.symm hij4.symm,
            artinGen_of_ne i hij1.symm hij3.symm]
        · simp only [artinAut_of, artinGen_of_ne j hk3 hk4, artinGen_of_ne i hk1 hk2]

/-- Distant elementary Artin automorphisms commute in `MulAut (FreeGroup (Fin n))`. -/
theorem artinAut_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    artinAut i * artinAut j = artinAut j * artinAut i := by
  rcases h with hij | hji
  · exact artinAut_comm_of_add_two_le hij
  · exact (artinAut_comm_of_add_two_le hji).symm

private lemma artinAut_braid_of_succ {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    artinAut i * artinAut j * artinAut i = artinAut j * artinAut i * artinAut j := by
  apply MulEquiv.toMonoidHom_injective
  ext k
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  have hs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hij1 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij2 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hij4 : strandSucc j ≠ strand i := hij2.symm
  have hij5 : strandSucc j ≠ strandSucc i :=
    (strandSucc_ne_strandSucc (Fin.ne_of_val_ne (by omega))).symm
  by_cases hk1 : k = strand i
  · subst hk1
    simp only [artinAut_of, artinGen_strand, artinGen_of_ne j hij1 hij2, map_mul, map_inv]
    rw [← hs]
    simp only [artinAut_of, artinGen_strand, map_mul, map_inv]
    rw [hs]
    simp only [artinGen_strandSucc, artinGen_of_ne i hij4 hij5]
    group
  · by_cases hk2 : k = strandSucc i
    · subst hk2
      rw [← hs]
      simp only [artinAut_of, artinGen_strand, map_mul, map_inv]
      rw [hs]
      simp only [artinAut_of, artinGen_strandSucc, artinGen_of_ne j hij1 hij2,
        artinGen_of_ne i hij4 hij5]
      simp only [artinGen_strand]
      rw [hs]
    · by_cases hk3 : k = strandSucc j
      · subst hk3
        simp only [artinAut_of, artinGen_of_ne i hij4 hij5, artinGen_strandSucc, hs,
          artinGen_strandSucc, artinGen_of_ne j hij1 hij2]
      · have hk2' : k ≠ strand j := hs ▸ hk2
        simp only [artinAut_of, artinGen_of_ne i hk1 hk2, artinGen_of_ne j hk2' hk3]

/-- Adjacent elementary Artin automorphisms satisfy the braid relation in
`MulAut (FreeGroup (Fin n))`. -/
theorem artinAut_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    artinAut i * artinAut j * artinAut i = artinAut j * artinAut i * artinAut j := by
  rcases h with hij | hji
  · exact artinAut_braid_of_succ hij
  · exact (artinAut_braid_of_succ hji).symm

/-- Artin's classical representation of `BraidGroup n` by automorphisms of `FreeGroup (Fin n)`. -/
def artinRep (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift artinAut (fun h ↦ artinAut_comm h) (fun h ↦ artinAut_braid h)

/-- Definitional formula for `artinRep n` via `BraidGroup.lift`. -/
lemma artinRep_def (n : ℕ) :
    artinRep n = lift artinAut (fun h ↦ artinAut_comm h) (fun h ↦ artinAut_braid h) :=
  (rfl)

/-- `artinRep n` sends each elementary crossing `sigma i` to `artinAut i`. -/
@[simp, grind =]
theorem artinRep_sigma {n : ℕ} (i : Fin (n - 1)) : artinRep n (sigma i) = artinAut i := by
  rw [artinRep_def, lift_sigma]

/-- Under `artinRep n`, `sigma i` maps `of (strand i)` to
`of (strand i) * of (strandSucc i) * (of (strand i))⁻¹`. -/
@[grind =]
theorem artinRep_sigma_strand {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i) (FreeGroup.of (strand i)) =
      FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) * (FreeGroup.of (strand i))⁻¹ := by
  rw [artinRep_sigma, artinAut_of, artinGen_strand]

/-- Under `artinRep n`, `sigma i` maps `of (strandSucc i)` to `of (strand i)`. -/
@[grind =]
theorem artinRep_sigma_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i) (FreeGroup.of (strandSucc i)) = FreeGroup.of (strand i) := by
  rw [artinRep_sigma, artinAut_of, artinGen_strandSucc]

/-- Under `artinRep n`, `sigma i` fixes `of k` whenever `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[grind =]
theorem artinRep_sigma_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    artinRep n (sigma i) (FreeGroup.of k) = FreeGroup.of k := by
  rw [artinRep_sigma, artinAut_of, artinGen_of_ne i hk₁ hk₂]

/-- Under `artinRep n`, `(sigma i)⁻¹` maps `of (strand i)` to `of (strandSucc i)`. -/
theorem artinRep_inv_sigma_strand {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i)⁻¹ (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  rw [map_inv, artinRep_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_strand]

/-- Under `artinRep n`, `(sigma i)⁻¹` maps `of (strandSucc i)` to
`(of (strandSucc i))⁻¹ * of (strand i) * of (strandSucc i)`. -/
theorem artinRep_inv_sigma_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i)⁻¹ (FreeGroup.of (strandSucc i)) =
      (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) := by
  rw [map_inv, artinRep_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_strandSucc]

/-- Under `artinRep n`, `(sigma i)⁻¹` fixes `of k` whenever `k ≠ strand i` and
`k ≠ strandSucc i`. -/
theorem artinRep_inv_sigma_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    artinRep n (sigma i)⁻¹ (FreeGroup.of k) = FreeGroup.of k := by
  rw [map_inv, artinRep_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_of_ne i hk₁ hk₂]

/-- Every elementary braid acts nontrivially under `artinRep`. -/
theorem artinRep_sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : artinRep n (sigma i) ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : MulAut (FreeGroup (Fin n)) ↦
    φ (FreeGroup.of (strandSucc i))) h
  rw [artinRep_sigma_strandSucc, MulAut.one_apply] at h1
  exact strand_ne_strandSucc i (FreeGroup.of_injective h1)

/-- Non-vacuity witness on two strands: `artinRep 2 (sigma 0)` is a nontrivial automorphism of
`FreeGroup (Fin 2)`. -/
theorem artinRep_two_sigma_zero_ne_one : artinRep 2 (sigma 0) ≠ 1 :=
  artinRep_sigma_ne_one 0

end ArtinRep

/-! ### 3. Strand-Inclusion Equivariance, Boundary Monodromy, and Inner-Automorphism Purity -/

section MonodromyAndEquivariance

private lemma artinRep_castSuccHom_sigma_map_castSucc {n : ℕ} (i : Fin (n - 1))
    (w : FreeGroup (Fin n)) :
    artinRep (n + 1) (castSuccHom n (sigma i)) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (artinRep n (sigma i) w) := by
  suffices ((artinRep (n + 1) (castSuccHom n (sigma i))).toMonoidHom).comp
      (FreeGroup.map Fin.castSucc) =
      (FreeGroup.map Fin.castSucc).comp (artinRep n (sigma i)).toMonoidHom from
    DFunLike.congr_fun this w
  ext k
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of, castSuccHom_sigma]
  set j : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
  have hL : (strand i).castSucc = strand j := Fin.ext (by simp [j])
  have hR : (strandSucc i).castSucc = strandSucc j := Fin.ext (by simp [j])
  by_cases hk₁ : k = strand i
  · subst hk₁
    rw [hL, artinRep_sigma_strand, artinRep_sigma_strand]
    simp only [map_mul, map_inv, FreeGroup.map.of, hL, hR]
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂
      rw [hR, artinRep_sigma_strandSucc, artinRep_sigma_strandSucc, ← hL, FreeGroup.map.of]
    · have hk₁' : k.castSucc ≠ strand j :=
        fun h ↦ hk₁ (Fin.castSucc_inj.mp (h.trans hL.symm))
      have hk₂' : k.castSucc ≠ strandSucc j :=
        fun h ↦ hk₂ (Fin.castSucc_inj.mp (h.trans hR.symm))
      rw [artinRep_sigma_of_ne j hk₁' hk₂', artinRep_sigma_of_ne i hk₁ hk₂, FreeGroup.map.of]

/-- Uniform strand inclusion `castSuccHom n` intertwines `artinRep` with
`FreeGroup.map Fin.castSucc`. -/
theorem artinRep_castSuccHom_map_castSucc (n : ℕ) (b : BraidGroup n) (w : FreeGroup (Fin n)) :
    artinRep (n + 1) (castSuccHom n b) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (artinRep n b w) := by
  induction b using sigma_induction_on generalizing w with
  | sigma i => exact artinRep_castSuccHom_sigma_map_castSucc i w
  | one => simp
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ihy, ihx]
  | inv x ihx =>
    rw [map_inv, map_inv, MulAut.inv_def]
    refine (MulEquiv.symm_apply_eq _).mpr ?_
    rw [ihx, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- `strandIncl` intertwines `artinRep` with `FreeGroup.map Fin.castSucc`. -/
theorem artinRep_strandIncl_map_castSucc {n : ℕ} (b : BraidGroup (n + 1))
    (w : FreeGroup (Fin (n + 1))) :
    artinRep (n + 2) (strandIncl b) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (artinRep (n + 1) b w) := by
  rw [← castSuccHom_succ, artinRep_castSuccHom_map_castSucc]

/-- Uniform strand inclusion `castSuccHom n` fixes the newly added generator `of (Fin.last n)`
under `artinRep (n + 1)`. -/
@[simp, grind =]
theorem artinRep_castSuccHom_of_last (n : ℕ) (b : BraidGroup n) :
    artinRep (n + 1) (castSuccHom n b) (FreeGroup.of (Fin.last n)) = FreeGroup.of (Fin.last n) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [castSuccHom_sigma]
    refine artinRep_sigma_of_ne ⟨i.val, by omega⟩ ?_ ?_
    · exact Fin.ne_of_val_ne (by simp; omega)
    · exact Fin.ne_of_val_ne (by simp; omega)
  | one => simp
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, MulAut.mul_apply, ihy, ihx]
  | inv x ihx =>
    rw [map_inv, map_inv, MulAut.inv_def]
    exact (MulEquiv.symm_apply_eq _).mpr ihx.symm

/-- `strandIncl` fixes the top generator `of (Fin.last (n + 1))` under `artinRep (n + 2)`. -/
@[simp, grind =]
theorem artinRep_strandIncl_of_last {n : ℕ} (b : BraidGroup (n + 1)) :
    artinRep (n + 2) (strandIncl b) (FreeGroup.of (Fin.last (n + 1))) =
      FreeGroup.of (Fin.last (n + 1)) := by
  rw [← castSuccHom_succ, artinRep_castSuccHom_of_last]

/-- The ordered boundary monodromy word `P_n = x_0 * x_1 * ⋯ * x_{n-1}` in `FreeGroup (Fin n)`. -/
def orderedGenProd (n : ℕ) : FreeGroup (Fin n) :=
  ((List.finRange n).map FreeGroup.of).prod

/-- Definitional list-product formula for `orderedGenProd n`. -/
lemma orderedGenProd_def (n : ℕ) :
    orderedGenProd n = ((List.finRange n).map FreeGroup.of).prod :=
  (rfl)

/-- On `0` generators, `orderedGenProd 0` is `1`. -/
@[simp, grind =]
theorem orderedGenProd_zero : orderedGenProd 0 = 1 :=
  (rfl)

/-- Right-appending recurrence `P_{n+1} = map castSucc P_n * x_n` for `orderedGenProd`. -/
theorem orderedGenProd_succ_castSucc (n : ℕ) :
    orderedGenProd (n + 1) =
      FreeGroup.map Fin.castSucc (orderedGenProd n) * FreeGroup.of (Fin.last n) := by
  rw [orderedGenProd_def, orderedGenProd_def, List.finRange_succ_last, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, map_list_prod, List.map_map,
    List.map_map]
  rfl

/-- On `1` generator, `orderedGenProd 1` is `of 0`. -/
@[simp, grind =]
theorem orderedGenProd_one : orderedGenProd 1 = FreeGroup.of 0 := by
  rw [orderedGenProd_succ_castSucc, orderedGenProd_zero, map_one, one_mul]
  rfl

private lemma isReduced_map_true {α : Type*} (l : List α) :
    FreeGroup.IsReduced (l.map fun a ↦ (a, true)) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton a
    | cons b t => exact List.IsChain.cons_cons (fun _ ↦ rfl) ih

private lemma toWord_prod_map_of {α : Type*} [DecidableEq α] (l : List α) :
    ((l.map FreeGroup.of).prod).toWord = l.map fun a ↦ (a, true) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, FreeGroup.toWord_mul, FreeGroup.toWord_of, ih,
      List.singleton_append]
    exact (isReduced_map_true (a :: l)).reduce_eq

/-- The reduced word of `orderedGenProd n` is the positive ascending list
`[(0, true), …, (n - 1, true)]`. -/
theorem toWord_orderedGenProd (n : ℕ) :
    (orderedGenProd n).toWord = (List.finRange n).map (fun i ↦ (i, true)) := by
  rw [orderedGenProd_def]
  exact toWord_prod_map_of (List.finRange n)

/-- For `1 ≤ n`, the ordered boundary monodromy word `orderedGenProd n` is nontrivial. -/
theorem orderedGenProd_ne_one {n : ℕ} (hn : 1 ≤ n) : orderedGenProd n ≠ 1 := by
  intro h
  have hw := congrArg (fun w : FreeGroup (Fin n) ↦ w.toWord.length) h
  rw [toWord_orderedGenProd, FreeGroup.toWord_one, List.length_map, List.length_finRange,
    List.length_nil] at hw
  omega

private lemma artinAut_orderedGenProd : ∀ (n : ℕ) (i : Fin (n - 1)),
    artinAut i (orderedGenProd n) = orderedGenProd n
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    by_cases hi : i.val < m
    · set j : Fin ((m + 1) - 1) := ⟨i.val, hi⟩
      have hcast : sigma i = strandIncl (sigma j) := by
        rw [strandIncl_sigma]
        exact congrArg sigma (Fin.ext rfl)
      rw [← artinRep_sigma, hcast, orderedGenProd_succ_castSucc, map_mul,
        artinRep_strandIncl_map_castSucc, artinRep_strandIncl_of_last, artinRep_sigma,
        artinAut_orderedGenProd (m + 1) j]
    · have him : i.val = m := by have := i.isLt; omega
      have hlast : i = Fin.last m := Fin.ext him
      subst hlast
      rw [orderedGenProd_succ_castSucc (m + 1), orderedGenProd_succ_castSucc m,
        map_mul (FreeGroup.map Fin.castSucc), FreeGroup.map.of, mul_assoc, map_mul]
      have hfix : artinAut (n := m + 2) (Fin.last m)
          (FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc (orderedGenProd m))) =
          FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc (orderedGenProd m)) := by
        induction orderedGenProd m using FreeGroup.induction_on with
        | one => simp
        | of k =>
          simp only [FreeGroup.map.of]
          rw [artinAut_of]
          exact artinGen_of_ne (n := m + 2) (Fin.last m)
            (Fin.ne_of_val_ne (by simp; have := k.isLt; omega))
            (Fin.ne_of_val_ne (by simp; have := k.isLt; omega))
        | inv_of k hk => simp only [map_inv, hk]
        | mul u v hu hv => simp only [map_mul, hu, hv]
      have hL : (Fin.last m).castSucc = strand (n := m + 2) (Fin.last m) := Fin.ext (by simp)
      have hR : Fin.last (m + 1) = strandSucc (n := m + 2) (Fin.last m) := Fin.ext (by simp)
      rw [hfix, hL, hR, map_mul, artinAut_of, artinAut_of, artinGen_strand, artinGen_strandSucc]
      group

/-- Boundary monodromy invariance: every braid `b : BraidGroup n` fixes `orderedGenProd n` under
`artinRep n`. -/
@[simp, grind =]
theorem artinRep_orderedGenProd (n : ℕ) (b : BraidGroup n) :
    artinRep n b (orderedGenProd n) = orderedGenProd n := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [artinRep_sigma]
    exact artinAut_orderedGenProd n i
  | one => simp
  | mul x y ihx ihy =>
    rw [map_mul, MulAut.mul_apply, ihy, ihx]
  | inv x ihx =>
    rw [map_inv, MulAut.inv_def]
    exact (MulEquiv.symm_apply_eq _).mpr ihx.symm

/-- Basis-permutation conjugacy: every braid `b : BraidGroup n` maps each basis generator `of k`
under `artinRep n` to a conjugate of `of (permHom n b k)`. -/
theorem exists_conj_artinRep_of (n : ℕ) (b : BraidGroup n) (k : Fin n) :
    ∃ w : FreeGroup (Fin n),
      artinRep n b (FreeGroup.of k) = w * FreeGroup.of (permHom n b k) * w⁻¹ := by
  induction b using sigma_induction_on generalizing k with
  | sigma i =>
    rw [permHom_sigma, transposition_eq_swap]
    by_cases hk₁ : k = strand i
    · subst hk₁
      refine ⟨FreeGroup.of (strand i), ?_⟩
      rw [Equiv.swap_apply_left, artinRep_sigma_strand]
    · by_cases hk₂ : k = strandSucc i
      · subst hk₂
        refine ⟨1, ?_⟩
        rw [Equiv.swap_apply_right, artinRep_sigma_strandSucc, one_mul, inv_one, mul_one]
      · refine ⟨1, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne hk₁ hk₂, artinRep_sigma_of_ne i hk₁ hk₂,
          one_mul, inv_one, mul_one]
  | one =>
    exact ⟨1, by simp⟩
  | mul x y ihx ihy =>
    obtain ⟨wy, hwy⟩ := ihy k
    obtain ⟨wx, hwx⟩ := ihx (permHom n y k)
    refine ⟨artinRep n x wy * wx, ?_⟩
    rw [map_mul, MulAut.mul_apply, hwy, map_mul, map_mul, map_inv, hwx, map_mul,
      Equiv.Perm.mul_apply]
    group
  | inv x ihx =>
    set m := (permHom n x)⁻¹ k
    obtain ⟨wx, hwx⟩ := ihx m
    have hm : permHom n x m = k := (permHom n x).apply_symm_apply k
    rw [hm] at hwx
    refine ⟨artinRep n x⁻¹ wx⁻¹, ?_⟩
    have heq : FreeGroup.of k = wx⁻¹ * artinRep n x (FreeGroup.of m) * wx := by
      rw [hwx]
      group
    have himg := congrArg (artinRep n x⁻¹) heq
    rw [map_mul, map_mul, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      MulAut.one_apply] at himg
    rw [himg, map_inv (permHom n)]
    change artinRep n x⁻¹ wx⁻¹ * FreeGroup.of m * artinRep n x⁻¹ wx =
      artinRep n x⁻¹ wx⁻¹ * FreeGroup.of m * (artinRep n x⁻¹ wx⁻¹)⁻¹
    rw [map_inv, inv_inv]

private def coordExpHom {α : Type*} [DecidableEq α] (a : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1

/-- Purity criterion for inner automorphisms: any braid `b : BraidGroup n` whose image under
`artinRep n` is an inner automorphism `MulAut.conj c` lies in `pureSubgroup n`. -/
theorem mem_pureSubgroup_of_artinRep_eq_conj {n : ℕ} {b : BraidGroup n} {c : FreeGroup (Fin n)}
    (h : artinRep n b = MulAut.conj c) : b ∈ pureSubgroup n := by
  rw [mem_pureSubgroup]
  ext k
  obtain ⟨w, hw⟩ := exists_conj_artinRep_of n b k
  have h1 : artinRep n b (FreeGroup.of k) = c * FreeGroup.of k * c⁻¹ := by
    rw [h, MulAut.conj_apply]
  have hexp := congrArg (coordExpHom k) (h1.symm.trans hw)
  simp only [coordExpHom, map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte] at hexp
  have hcomm : ∀ x y : Multiplicative ℤ, x * y * x⁻¹ = y := fun x y ↦ by
    rw [mul_comm x y, mul_inv_cancel_right]
  rw [hcomm, hcomm] at hexp
  split_ifs at hexp with hpk
  · exact congrArg Fin.val hpk
  · exfalso
    have h0 := congrArg Multiplicative.toAdd hexp
    simp at h0

end MonodromyAndEquivariance

end TauCeti.BraidGroup
