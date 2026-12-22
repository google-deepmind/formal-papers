module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue-Class Transpositions and Horizontal Class Transposition Groups

This module develops residue-class transpositions on `ℤ`, Kohl's class transposition group
$CT(\mathbb{Z}) \le \mathrm{Sym}(\mathbb{Z})$, horizontal class transposition groups $CT_n$,
cumulative horizontal groups $CT_{(n)}$, block intervals $R^k_n$, prefix blocks $R^{[k]}_n$,
synchronous actions, restriction isomorphisms $CT_n \simeq* CT^k_n \simeq* S_n$ and
$CT_n \simeq* CT^{[k]}_n \simeq* S_n$, and divisibility inclusions ($CT_n \le CT_m$ for
$n \mid m$, $CT_{(n)} \le CT_N$, and $CT^{[l]}_n \le CT^0_m$ for $m = l n$):

1. **Residue classes on `ℤ`**: `Int.residueClass`, `Int.mem_residueClass_iff_emod`, and
   `Int.disjoint_residueClass_iff_emod_ne`.
2. **Class transpositions**: explicit computable involutions `Equiv.Perm.classTransposition` and
   `Equiv.Perm.horizClassTransposition`.
3. **Class transposition groups**: `Equiv.Perm.classTranspositionGroup`,
   `Equiv.Perm.horizontalClassTranspositionGroup`, and
   `Equiv.Perm.cumulHorizClassTranspositionGroup`.
4. **Blocks and synchronous actions**: `Int.blockInterval`, `Int.blockIntervalEquivFin`,
   `Int.prefixBlocks`, `Int.prefixBlocksEquivFin`, and synchronous invariance of $CT_n$.
5. **Restriction isomorphisms and divisibility inclusions**: `Equiv.Perm.blockRestrictHom`
   (`CT^k_n`), `Equiv.Perm.syncSwap`, `Equiv.Perm.prefixRestrictHom` (`CT^{[k]}_n`),
   isomorphisms to `Equiv.Perm (Fin n)`, and divisibility inclusions.

## Main declarations

- `Int.residueClass`, `Int.residueClass_def`, `Int.mem_residueClass_iff`,
  `Int.mem_residueClass_iff_emod`, `Int.disjoint_residueClass_iff_emod_ne`,
  `Int.one_lt_of_disjoint_residueClass`
- `Equiv.Perm.classTransposition`, `Equiv.Perm.classTransposition_def`,
  `Equiv.Perm.classTransposition_apply_left`, `Equiv.Perm.classTransposition_apply_right`,
  `Equiv.Perm.classTransposition_apply_of_notMem`, `Equiv.Perm.classTransposition_sq`,
  `Equiv.Perm.classTransposition_symm`, `Equiv.Perm.classTransposition_nonneg_iff`
- `Equiv.Perm.horizClassTransposition`, `Equiv.Perm.horizClassTransposition_def`,
  `Equiv.Perm.horizClassTransposition_self`, `Equiv.Perm.horizClassTransposition_comm`,
  `Equiv.Perm.horizClassTransposition_sq`, `Equiv.Perm.horizClassTransposition_apply_add_mul`,
  `Equiv.Perm.horizClassTransposition_apply_of_emod_ne`,
  `Equiv.Perm.horizClassTransposition_eq_classTransposition`
- `Equiv.Perm.classTranspositionGroup`, `Equiv.Perm.horizontalClassTranspositionGroup`,
  `Equiv.Perm.cumulHorizClassTranspositionGroup`,
  `Equiv.Perm.horizontalClassTranspositionGroup_le_classTranspositionGroup`,
  `Equiv.Perm.horizontalClassTranspositionGroup_le_cumul`,
  `Equiv.Perm.cumulHorizClassTranspositionGroup_mono`,
  `Equiv.Perm.cumulHorizClassTranspositionGroup_succ`
- `Int.blockInterval`, `Int.blockIntervalEquivFin`, `Int.prefixBlocks`, `Int.prefixBlocksEquivFin`,
  `Int.prefixBlocks_eq_iUnion`, `Int.prefixBlocks_eq_blockInterval_zero`
- `Equiv.Perm.mem_blockInterval_of_mem_horizClassTranspositionGroup`,
  `Equiv.Perm.horizClassTranspositionGroup_sync_apply`,
  `Equiv.Perm.horizClassTranspositionGroup_apply_fin_bounds`,
  `Equiv.Perm.mem_prefixBlocks_of_mem_horizClassTranspositionGroup`
- `Equiv.Perm.blockRestrictHom`, `Equiv.Perm.blockRestrictGroup`,
  `Equiv.Perm.blockRestrictHom_bijective`, `Equiv.Perm.blockRestrictGroup_eq_top`,
  `Equiv.Perm.horizClassTranspositionGroupMulEquivPerm`,
  `Equiv.Perm.horizClassTranspositionGroupMulEquivBlockRestrict`
- `Equiv.Perm.syncSwap`, `Equiv.Perm.syncSwap_eq_finset_prod`, `Equiv.Perm.prefixRestrictHom`,
  `Equiv.Perm.prefixRestrictGroup`, `Equiv.Perm.prefixRestrictHom_injective`,
  `Equiv.Perm.prefixRestrictHom_horizClassTransposition_eq_syncSwap`,
  `Equiv.Perm.prefixRestrictGroup_eq_closure_syncSwap`,
  `Equiv.Perm.horizClassTranspositionGroupMulEquivPrefixRestrict`,
  `Equiv.Perm.prefixRestrictGroupMulEquivPerm`
- `Equiv.Perm.horizontalClassTranspositionGroup_le_of_dvd`,
  `Equiv.Perm.cumulHorizClassTranspositionGroup_le_horizontal_lcm`,
  `Equiv.Perm.prefixRestrictGroup_le_blockRestrictGroup_zero`,
  `Equiv.Perm.permCongr_prefixRestrictGroup_le_blockRestrictGroup_zero`

## References

* Junyao Pan, *A note on the horizontal class transposition group*, arXiv:2604.12553 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Residue classes on `ℤ` -/

namespace Int

/-- The residue class $r(m) = \{r + k m \mid k \in \mathbb{Z}\} \subseteq \mathbb{Z}$. -/
def residueClass (r : ℤ) (m : ℕ) : Set ℤ :=
  {z : ℤ | ∃ k : ℤ, z = r + k * (m : ℤ)}

theorem residueClass_def (r : ℤ) (m : ℕ) :
    residueClass r m = {z : ℤ | ∃ k : ℤ, z = r + k * (m : ℤ)} := rfl

theorem mem_residueClass_iff {r z : ℤ} {m : ℕ} :
    z ∈ residueClass r m ↔ ∃ k : ℤ, z = r + k * (m : ℤ) := Iff.rfl

theorem self_mem_residueClass (r : ℤ) (m : ℕ) : r ∈ residueClass r m := ⟨0, by simp⟩

theorem add_mul_mem_residueClass (r k : ℤ) (m : ℕ) : r + k * (m : ℤ) ∈ residueClass r m := ⟨k, rfl⟩

@[simp]
theorem residueClass_zero (r : ℤ) : residueClass r 0 = {r} := by
  ext z; simp [mem_residueClass_iff]

/-- Divisibility characterization of membership in `Int.residueClass`. -/
theorem mem_residueClass_iff_dvd {r z : ℤ} {m : ℕ} : z ∈ residueClass r m ↔ (m : ℤ) ∣ z - r :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [sub_eq_iff_eq_add.mp hk]; ring⟩⟩

/-- Modulo-difference characterization of membership in `Int.residueClass`. -/
theorem mem_residueClass_iff_emod_sub {r z : ℤ} {m : ℕ} :
    z ∈ residueClass r m ↔ (z - r) % (m : ℤ) = 0 := by
  rw [mem_residueClass_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-- For a positive modulus `0 < m`, `z ∈ Int.residueClass r m` iff `z % m = r % m`. -/
theorem mem_residueClass_iff_emod {r z : ℤ} {m : ℕ} (_hm : 0 < m) :
    z ∈ residueClass r m ↔ z % (m : ℤ) = r % (m : ℤ) := by
  rw [mem_residueClass_iff_emod_sub, Int.emod_eq_emod_iff_emod_sub_eq_zero]

/-- For `0 < m`, two residue classes modulo `m` are disjoint iff `r₁ % m ≠ r₂ % m`. -/
theorem disjoint_residueClass_iff_emod_ne {r₁ r₂ : ℤ} {m : ℕ} (hm : 0 < m) :
    Disjoint (residueClass r₁ m) (residueClass r₂ m) ↔ r₁ % (m : ℤ) ≠ r₂ % (m : ℤ) := by
  rw [Set.disjoint_left]
  refine ⟨fun h heq ↦ h (self_mem_residueClass r₁ m) ((mem_residueClass_iff_emod hm).mpr heq), ?_⟩
  intro hne z hz₁ hz₂
  rw [mem_residueClass_iff_emod hm] at hz₁ hz₂
  exact hne (hz₁.symm.trans hz₂)

/-- Distinct elements of `Fin n` determine disjoint residue classes modulo `n`. -/
theorem disjoint_residueClass_of_fin_ne {n : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Disjoint (residueClass (r₁ : ℤ) n) (residueClass (r₂ : ℤ) n) := by
  rw [disjoint_residueClass_iff_emod_ne r₁.pos,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₂.isLt)]
  exact fun h ↦ hne (Fin.ext (Int.ofNat.inj h))

/-- Disjointness of two positive-modulus residue classes forces `1 < m₁` and `1 < m₂`. -/
theorem one_lt_of_disjoint_residueClass {r₁ r₂ : ℤ} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (residueClass r₁ m₁) (residueClass r₂ m₂)) :
    1 < m₁ ∧ 1 < m₂ := by
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · have hm1 : m₁ = 1 := by omega
    subst hm1
    exact Set.disjoint_left.mp hdisj ⟨r₂ - r₁, by ring⟩ (self_mem_residueClass r₂ m₂)
  · have hm2 : m₂ = 1 := by omega
    subst hm2
    exact Set.disjoint_left.mp hdisj (self_mem_residueClass r₁ m₁) ⟨r₁ - r₂, by ring⟩

end Int

/-! ### 2. General class transpositions and horizontal class transpositions -/

namespace Equiv.Perm

/-- The **class transposition** $\tau_{r_1(m_1), r_2(m_2)} \in \mathrm{Perm}(\mathbb{Z})$
interchanging $r_1 + k m_1$ and $r_2 + k m_2$ for every $k \in \mathbb{Z}$ and fixing
$\mathbb{Z} \setminus (r_1(m_1) \cup r_2(m_2))$ pointwise, given disjoint residue classes with
positive moduli `0 < m₁` and `0 < m₂`. -/
def classTransposition (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) : Perm ℤ :=
  let f : ℤ → ℤ := fun z ↦
    if (z - r₁) % (m₁ : ℤ) = 0 then r₂ + ((z - r₁) / (m₁ : ℤ)) * (m₂ : ℤ)
    else if (z - r₂) % (m₂ : ℤ) = 0 then r₁ + ((z - r₂) / (m₂ : ℤ)) * (m₁ : ℤ)
    else z
  have hinv : Function.Involutive f := by
    intro z
    dsimp only [f]
    have hm₁_ne : (m₁ : ℤ) ≠ 0 := by omega
    have hm₂_ne : (m₂ : ℤ) ≠ 0 := by omega
    by_cases h₁ : (z - r₁) % (m₁ : ℤ) = 0
    · simp only [h₁, ↓reduceIte]
      set k : ℤ := (z - r₁) / (m₁ : ℤ)
      have hnot₁ : ((r₂ + k * (m₂ : ℤ)) - r₁) % (m₁ : ℤ) ≠ 0 := by
        intro h
        rw [← Int.mem_residueClass_iff_emod_sub] at h
        exact Set.disjoint_right.mp hdisj (Int.add_mul_mem_residueClass r₂ k m₂) h
      have hmod₂ : ((r₂ + k * (m₂ : ℤ)) - r₂) % (m₂ : ℤ) = 0 := by
        rw [add_sub_cancel_left]; exact Int.mul_emod_left k (m₂ : ℤ)
      have hdiv₂ : ((r₂ + k * (m₂ : ℤ)) - r₂) / (m₂ : ℤ) = k := by
        rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel k hm₂_ne
      have hmul : k * (m₁ : ℤ) = z - r₁ := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h₁)
      simp only [hnot₁, hmod₂, hdiv₂, ↓reduceIte]; linarith
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : (z - r₂) % (m₂ : ℤ) = 0
      · simp only [h₂, ↓reduceIte]
        set k : ℤ := (z - r₂) / (m₂ : ℤ)
        have hmod₁ : ((r₁ + k * (m₁ : ℤ)) - r₁) % (m₁ : ℤ) = 0 := by
          rw [add_sub_cancel_left]; exact Int.mul_emod_left k (m₁ : ℤ)
        have hdiv₁ : ((r₁ + k * (m₁ : ℤ)) - r₁) / (m₁ : ℤ) = k := by
          rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel k hm₁_ne
        have hmul : k * (m₂ : ℤ) = z - r₂ := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h₂)
        simp only [hmod₁, hdiv₁, ↓reduceIte]; linarith
      · simp only [h₁, h₂, ↓reduceIte]
  ⟨f, f, hinv, hinv⟩

theorem classTransposition_def (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) (z : ℤ) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj z =
      if (z - r₁) % (m₁ : ℤ) = 0 then r₂ + ((z - r₁) / (m₁ : ℤ)) * (m₂ : ℤ)
      else if (z - r₂) % (m₂ : ℤ) = 0 then r₁ + ((z - r₂) / (m₂ : ℤ)) * (m₁ : ℤ)
      else z := rfl

@[simp, grind =]
theorem classTransposition_apply_left (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) (k : ℤ) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj (r₁ + k * (m₁ : ℤ)) = r₂ + k * (m₂ : ℤ) := by
  have hm₁_ne : (m₁ : ℤ) ≠ 0 := by omega
  rw [classTransposition_def]
  have hmod : (r₁ + k * (m₁ : ℤ) - r₁) % (m₁ : ℤ) = 0 := by
    rw [add_sub_cancel_left]; exact Int.mul_emod_left k (m₁ : ℤ)
  have hdiv : (r₁ + k * (m₁ : ℤ) - r₁) / (m₁ : ℤ) = k := by
    rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel k hm₁_ne
  simp only [hmod, hdiv, ↓reduceIte]

@[simp, grind =]
theorem classTransposition_apply_right (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) (k : ℤ) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj (r₂ + k * (m₂ : ℤ)) = r₁ + k * (m₁ : ℤ) := by
  have hm₂_ne : (m₂ : ℤ) ≠ 0 := by omega
  rw [classTransposition_def]
  have hnot₁ : (r₂ + k * (m₂ : ℤ) - r₁) % (m₁ : ℤ) ≠ 0 := by
    intro h
    rw [← Int.mem_residueClass_iff_emod_sub] at h
    exact Set.disjoint_right.mp hdisj (Int.add_mul_mem_residueClass r₂ k m₂) h
  have hmod₂ : (r₂ + k * (m₂ : ℤ) - r₂) % (m₂ : ℤ) = 0 := by
    rw [add_sub_cancel_left]; exact Int.mul_emod_left k (m₂ : ℤ)
  have hdiv₂ : (r₂ + k * (m₂ : ℤ) - r₂) / (m₂ : ℤ) = k := by
    rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel k hm₂_ne
  simp only [hnot₁, hmod₂, hdiv₂, ↓reduceIte]

/-- `classTransposition` fixes every integer outside both residue classes. -/
theorem classTransposition_apply_of_notMem (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) {z : ℤ}
    (hz₁ : z ∉ Int.residueClass r₁ m₁) (hz₂ : z ∉ Int.residueClass r₂ m₂) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj z = z := by
  rw [classTransposition_def]; rw [Int.mem_residueClass_iff_emod_sub] at hz₁ hz₂
  simp only [hz₁, hz₂, ↓reduceIte]

@[simp]
theorem classTransposition_symm (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    (classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj).symm =
      classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj := rfl

@[simp]
theorem classTransposition_inv (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    (classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj)⁻¹ =
      classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj := rfl

@[simp]
theorem classTransposition_mul_self (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj *
        classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj = 1 := by
  refine Equiv.ext fun z ↦ ?_
  have h := (classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj).left_inv z
  simpa [classTransposition_symm] using h

@[simp]
theorem classTransposition_sq (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj ^ 2 = 1 := by
  rw [sq, classTransposition_mul_self]

/-- Symmetry in the two residue classes for `Equiv.Perm.classTransposition`. -/
theorem classTransposition_comm (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj =
      classTransposition r₂ m₂ r₁ m₁ hm₂ hm₁ hdisj.symm := by
  ext z
  by_cases hz₁ : z ∈ Int.residueClass r₁ m₁
  · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₁; simp
  · by_cases hz₂ : z ∈ Int.residueClass r₂ m₂
    · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₂; simp
    · rw [classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂,
        classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₂ hz₁]

/-- Every general class transposition with disjoint residue classes is nontrivial. -/
theorem classTransposition_ne_one (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Perm ℤ ↦ σ r₁) h
  have hleft := classTransposition_apply_left r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj 0
  simp only [zero_mul, add_zero, Perm.one_apply] at h0 hleft
  exact Set.disjoint_left.mp hdisj (Int.self_mem_residueClass r₁ m₁)
    ((hleft.symm.trans h0) ▸ Int.self_mem_residueClass r₂ m₂)

/-- Canonical class transpositions (`0 ≤ r₁ < m₁`, `0 ≤ r₂ < m₂`) preserve `ℤ≥0`. -/
theorem classTransposition_nonneg_iff (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂))
    (hr₁₀ : 0 ≤ r₁) (hr₁m : r₁ < (m₁ : ℤ)) (hr₂₀ : 0 ≤ r₂) (hr₂m : r₂ < (m₂ : ℤ))
    (z : ℤ) :
    0 ≤ classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj z ↔ 0 ≤ z := by
  by_cases hz₁ : z ∈ Int.residueClass r₁ m₁
  · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₁; rw [classTransposition_apply_left]
    exact ⟨fun h ↦ by have hk : 0 ≤ k := (by nlinarith); nlinarith,
      fun h ↦ by have hk : 0 ≤ k := (by nlinarith); nlinarith⟩
  · by_cases hz₂ : z ∈ Int.residueClass r₂ m₂
    · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₂; rw [classTransposition_apply_right]
      exact ⟨fun h ↦ by have hk : 0 ≤ k := (by nlinarith); nlinarith,
        fun h ↦ by have hk : 0 ≤ k := (by nlinarith); nlinarith⟩
    · rw [classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂]

/-- The **horizontal class transposition** $\tau_{r_1(n), r_2(n)} \in \mathrm{Perm}(\mathbb{Z})$
interchanging $r_1 + k n$ and $r_2 + k n$ for every $k \in \mathbb{Z}$ and fixing all other
integers (equal to `1` when `r₁ = r₂`). -/
def horizClassTransposition (n : ℕ) (r₁ r₂ : Fin n) : Perm ℤ :=
  let f : ℤ → ℤ := fun z ↦
    if z % (n : ℤ) = (r₁ : ℤ) then (r₂ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
    else if z % (n : ℤ) = (r₂ : ℤ) then (r₁ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
    else z
  have hinv : Function.Involutive f := by
    intro z
    dsimp only [f]
    have hn_ne : (n : ℤ) ≠ 0 := (Int.natCast_pos.mpr r₁.pos).ne'
    have hStep : ∀ (a b : Fin n), z % (n : ℤ) = (a : ℤ) →
        (((b : ℤ) + (z / (n : ℤ)) * (n : ℤ)) % (n : ℤ) = (b : ℤ) ∧
          ((b : ℤ) + (z / (n : ℤ)) * (n : ℤ)) / (n : ℤ) = z / (n : ℤ) ∧
          (a : ℤ) + (z / (n : ℤ)) * (n : ℤ) = z) := fun a b ha ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.isLt)]
      · rw [Int.add_mul_ediv_right _ _ hn_ne,
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.isLt), zero_add]
      · have hid := Int.mul_ediv_add_emod z (n : ℤ); rw [ha] at hid; linarith
    by_cases h₁ : z % (n : ℤ) = (r₁ : ℤ)
    · obtain ⟨hmod, hdiv, hid⟩ := hStep r₁ r₂ h₁
      simp only [h₁, ↓reduceIte]
      by_cases heq : r₁ = r₂
      · subst heq; simp only [hmod, hdiv, ↓reduceIte]; exact hid
      · have hne : (r₂ : ℤ) ≠ (r₁ : ℤ) := fun h ↦ heq (Fin.ext (Int.ofNat.inj h).symm)
        simp only [hmod, hne, hdiv, ↓reduceIte]; exact hid
    · by_cases h₂ : z % (n : ℤ) = (r₂ : ℤ)
      · obtain ⟨hmod, hdiv, hid⟩ := hStep r₂ r₁ h₂
        simp only [h₁, ↓reduceIte]
        simp only [h₂, ↓reduceIte]
        simp only [hmod, hdiv, ↓reduceIte]; exact hid
      · simp only [h₁, h₂, ↓reduceIte]
  ⟨f, f, hinv, hinv⟩

theorem horizClassTransposition_def (n : ℕ) (r₁ r₂ : Fin n) (z : ℤ) :
    horizClassTransposition n r₁ r₂ z =
      if z % (n : ℤ) = (r₁ : ℤ) then (r₂ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
      else if z % (n : ℤ) = (r₂ : ℤ) then (r₁ : ℤ) + (z / (n : ℤ)) * (n : ℤ)
      else z := rfl

@[simp]
theorem horizClassTransposition_self (n : ℕ) (r : Fin n) :
    horizClassTransposition n r r = 1 := by
  ext z; rw [horizClassTransposition_def, Perm.one_apply]
  split_ifs with h
  · have hid := Int.mul_ediv_add_emod z (n : ℤ); rw [h] at hid; linarith
  · rfl

/-- Symmetry of `Equiv.Perm.horizClassTransposition` in `r₁` and `r₂`. -/
theorem horizClassTransposition_comm (n : ℕ) (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ = horizClassTransposition n r₂ r₁ := by
  ext z
  by_cases heq : r₁ = r₂
  · subst heq; rfl
  · simp only [horizClassTransposition_def]
    by_cases h₁ : z % (n : ℤ) = (r₁ : ℤ)
    · have hne : (r₁ : ℤ) ≠ (r₂ : ℤ) := fun h ↦ heq (Fin.ext (Int.ofNat.inj h))
      simp only [h₁, hne, ↓reduceIte]
    · by_cases h₂ : z % (n : ℤ) = (r₂ : ℤ)
      · have hne : (r₂ : ℤ) ≠ (r₁ : ℤ) := fun h ↦ heq (Fin.ext (Int.ofNat.inj h.symm))
        simp only [h₂, hne, ↓reduceIte]
      · simp only [h₁, h₂, ↓reduceIte]

@[simp]
theorem horizClassTransposition_symm (n : ℕ) (r₁ r₂ : Fin n) :
    (horizClassTransposition n r₁ r₂).symm = horizClassTransposition n r₁ r₂ := rfl

@[simp]
theorem horizClassTransposition_inv (n : ℕ) (r₁ r₂ : Fin n) :
    (horizClassTransposition n r₁ r₂)⁻¹ = horizClassTransposition n r₁ r₂ := rfl

@[simp]
theorem horizClassTransposition_mul_self (n : ℕ) (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ * horizClassTransposition n r₁ r₂ = 1 := by
  refine Equiv.ext fun z ↦ ?_
  have h := (horizClassTransposition n r₁ r₂).left_inv z
  simpa [horizClassTransposition_symm] using h

@[simp]
theorem horizClassTransposition_sq (n : ℕ) (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ ^ 2 = 1 := by
  rw [sq, horizClassTransposition_mul_self]

@[simp, grind =]
theorem horizClassTransposition_apply_add_mul (n : ℕ) (r₁ r₂ : Fin n) (k : ℤ) :
    horizClassTransposition n r₁ r₂ ((r₁ : ℤ) + k * (n : ℤ)) = (r₂ : ℤ) + k * (n : ℤ) := by
  have hn_ne : (n : ℤ) ≠ 0 := (Int.natCast_pos.mpr r₁.pos).ne'
  rw [horizClassTransposition_def]
  have hmod : ((r₁ : ℤ) + k * (n : ℤ)) % (n : ℤ) = (r₁ : ℤ) := by
    rw [Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt)]
  have hdiv : ((r₁ : ℤ) + k * (n : ℤ)) / (n : ℤ) = k := by
    rw [Int.add_mul_ediv_right _ _ hn_ne,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt), zero_add]
  simp only [hmod, hdiv, ↓reduceIte]

@[simp, grind =]
theorem horizClassTransposition_apply_add_mul_right (n : ℕ) (r₁ r₂ : Fin n) (k : ℤ) :
    horizClassTransposition n r₁ r₂ ((r₂ : ℤ) + k * (n : ℤ)) = (r₁ : ℤ) + k * (n : ℤ) := by
  rw [horizClassTransposition_comm, horizClassTransposition_apply_add_mul]

@[simp, grind =]
theorem horizClassTransposition_apply_mul_add (n : ℕ) (r₁ r₂ : Fin n) (k : ℤ) :
    horizClassTransposition n r₁ r₂ (k * (n : ℤ) + (r₁ : ℤ)) = k * (n : ℤ) + (r₂ : ℤ) := by
  rw [add_comm (k * (n : ℤ)) (r₁ : ℤ), horizClassTransposition_apply_add_mul, add_comm]

/-- `horizClassTransposition` fixes integers congruent to neither `r₁` nor `r₂` modulo `n`. -/
theorem horizClassTransposition_apply_of_emod_ne {n : ℕ} {r₁ r₂ : Fin n} {z : ℤ}
    (h₁ : z % (n : ℤ) ≠ (r₁ : ℤ)) (h₂ : z % (n : ℤ) ≠ (r₂ : ℤ)) :
    horizClassTransposition n r₁ r₂ z = z := by
  simp only [horizClassTransposition_def, h₁, h₂, ↓reduceIte]

/-- When `r₁ ≠ r₂`, `horizClassTransposition n r₁ r₂` equals `classTransposition r₁ n r₂ n`. -/
theorem horizClassTransposition_eq_classTransposition {n : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    horizClassTransposition n r₁ r₂ =
      classTransposition (r₁ : ℤ) n (r₂ : ℤ) n r₁.pos r₂.pos
        (Int.disjoint_residueClass_of_fin_ne hne) := by
  ext z
  by_cases hz₁ : z ∈ Int.residueClass (r₁ : ℤ) n
  · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₁; simp
  · by_cases hz₂ : z ∈ Int.residueClass (r₂ : ℤ) n
    · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₂; simp
    · have hm₁ : z % (n : ℤ) ≠ (r₁ : ℤ) := fun h ↦ hz₁ <| by
        rw [Int.mem_residueClass_iff_emod r₁.pos, h,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt)]
      have hm₂ : z % (n : ℤ) ≠ (r₂ : ℤ) := fun h ↦ hz₂ <| by
        rw [Int.mem_residueClass_iff_emod r₂.pos, h,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₂.isLt)]
      rw [horizClassTransposition_apply_of_emod_ne hm₁ hm₂,
        classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂]

/-- Every horizontal class transposition commutes with translations by multiples of `n`. -/
theorem horizClassTransposition_add_mul_right (n : ℕ) (r₁ r₂ : Fin n) (k z : ℤ) :
    horizClassTransposition n r₁ r₂ (k * (n : ℤ) + z) =
      k * (n : ℤ) + horizClassTransposition n r₁ r₂ z := by
  have hn_ne : (n : ℤ) ≠ 0 := (Int.natCast_pos.mpr r₁.pos).ne'
  rw [horizClassTransposition_def, horizClassTransposition_def]
  rw [add_comm (k * (n : ℤ)) z, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hn_ne]
  split_ifs <;> ring

/-- Every horizontal class transposition modulo `n` preserves the Euclidean quotient `· / n`. -/
theorem horizClassTransposition_ediv (n : ℕ) (r₁ r₂ : Fin n) (z : ℤ) :
    horizClassTransposition n r₁ r₂ z / (n : ℤ) = z / (n : ℤ) := by
  have hn_ne : (n : ℤ) ≠ 0 := (Int.natCast_pos.mpr r₁.pos).ne'
  rw [horizClassTransposition_def]
  split_ifs
  · rw [Int.add_mul_ediv_right _ _ hn_ne,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₂.isLt), zero_add]
  · rw [Int.add_mul_ediv_right _ _ hn_ne,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt), zero_add]
  · rfl

/-! ### 3. Class transposition groups $CT(\mathbb{Z})$, $CT_n$, and $CT_{(n)}$ -/

/-- Kohl's **class transposition group** $CT(\mathbb{Z}) \le \mathrm{Perm}(\mathbb{Z})$, generated
by all canonical class transpositions $\tau_{r_1(m_1), r_2(m_2)}$ with $0 \le r_1 < m_1$,
$0 \le r_2 < m_2$, and $r_1(m_1) \cap r_2(m_2) = \emptyset$. -/
def classTranspositionGroup : Subgroup (Perm ℤ) :=
  Subgroup.closure {σ : Perm ℤ |
    ∃ (m₁ m₂ : ℕ) (r₁ : Fin m₁) (r₂ : Fin m₂)
      (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)),
      σ = classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj}

theorem classTranspositionGroup_def :
    classTranspositionGroup =
      Subgroup.closure {σ : Perm ℤ |
        ∃ (m₁ m₂ : ℕ) (r₁ : Fin m₁) (r₂ : Fin m₂)
          (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)),
          σ = classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj} := rfl

theorem classTransposition_mem_classTranspositionGroup {m₁ m₂ : ℕ} (r₁ : Fin m₁) (r₂ : Fin m₂)
    (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)) :
    classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj ∈
      classTranspositionGroup :=
  Subgroup.subset_closure ⟨m₁, m₂, r₁, r₂, hdisj, rfl⟩

/-- Every element of `classTranspositionGroup` preserves `ℤ≥0` (and `ℤ<0`). -/
theorem zero_le_apply_iff_of_mem_classTranspositionGroup {g : Perm ℤ}
    (hg : g ∈ classTranspositionGroup) (z : ℤ) : 0 ≤ g z ↔ 0 ≤ z := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem σ hσ =>
    rcases hσ with ⟨m₁, m₂, r₁, r₂, hdisj, rfl⟩
    exact classTransposition_nonneg_iff (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₁.isLt)
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₂.isLt) z
  | one => simp
  | mul _ _ _ _ ih₁ ih₂ => rw [Perm.mul_apply, ih₁, ih₂]
  | inv g _ ih => simpa using (ih (g⁻¹ z)).symm

/-- Sharpness witness: $\tau_{2(2), 1(2)}$ maps `0 ↦ -1` and hence lies outside `CT(ℤ)`. -/
theorem not_mem_classTranspositionGroup_unnormalized :
    classTransposition 2 2 1 2 (by omega) (by omega)
      ((Int.disjoint_residueClass_iff_emod_ne (m := 2) (by omega)).mpr (by decide)) ∉
      classTranspositionGroup := by
  intro hg
  have h := zero_le_apply_iff_of_mem_classTranspositionGroup hg 0
  have h0 : classTransposition 2 2 1 2 (by omega) (by omega)
      ((Int.disjoint_residueClass_iff_emod_ne (m := 2) (by omega)).mpr (by decide)) 0 = -1 := by
    rw [← show (2 : ℤ) + (-1 : ℤ) * ((2 : ℕ) : ℤ) = 0 by norm_num, classTransposition_apply_left]
    norm_num
  rw [h0] at h; omega

/-- The **horizontal class transposition group** $CT_n \le \mathrm{Perm}(\mathbb{Z})$, generated
by all horizontal class transpositions modulo `n`. -/
def horizontalClassTranspositionGroup (n : ℕ) : Subgroup (Perm ℤ) :=
  Subgroup.closure (Set.range fun p : Fin n × Fin n ↦ horizClassTransposition n p.1 p.2)

theorem horizontalClassTranspositionGroup_def (n : ℕ) :
    horizontalClassTranspositionGroup n =
      Subgroup.closure (Set.range fun p : Fin n × Fin n ↦ horizClassTransposition n p.1 p.2) :=
  rfl

theorem horizClassTransposition_mem_horizClassTranspositionGroup {n : ℕ} (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ ∈ horizontalClassTranspositionGroup n :=
  Subgroup.subset_closure ⟨(r₁, r₂), rfl⟩

@[simp]
theorem horizontalClassTranspositionGroup_zero :
    horizontalClassTranspositionGroup 0 = ⊥ := by
  rw [horizontalClassTranspositionGroup_def]
  have hempty : (Set.range fun p : Fin 0 × Fin 0 ↦ horizClassTransposition 0 p.1 p.2) = ∅ := by
    ext σ; simp
  rw [hempty, Subgroup.closure_empty]

@[simp]
theorem horizontalClassTranspositionGroup_one :
    horizontalClassTranspositionGroup 1 = ⊥ := by
  rw [horizontalClassTranspositionGroup_def, eq_bot_iff, Subgroup.closure_le]
  rintro σ ⟨⟨r₁, r₂⟩, rfl⟩
  dsimp only
  rw [Subsingleton.elim r₁ r₂, horizClassTransposition_self]
  exact Subgroup.mem_bot.mpr rfl

/-- Every horizontal class transposition group `CT_n` is contained in `CT(ℤ)`. -/
theorem horizontalClassTranspositionGroup_le_classTranspositionGroup (n : ℕ) :
    horizontalClassTranspositionGroup n ≤ classTranspositionGroup := by
  rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
  rintro σ ⟨⟨r₁, r₂⟩, rfl⟩
  dsimp only
  by_cases hne : r₁ = r₂
  · subst hne; rw [horizClassTransposition_self]; exact classTranspositionGroup.one_mem
  · rw [horizClassTransposition_eq_classTransposition hne]
    exact classTransposition_mem_classTranspositionGroup r₁ r₂ _

/-- The **cumulative horizontal class transposition group**
$CT_{(n)} = \langle CT_2, CT_3, \dots, CT_n \rangle \le \mathrm{Perm}(\mathbb{Z})$. -/
def cumulHorizClassTranspositionGroup (n : ℕ) : Subgroup (Perm ℤ) :=
  ⨆ m ∈ Set.Icc 2 n, horizontalClassTranspositionGroup m

theorem cumulHorizClassTranspositionGroup_def (n : ℕ) :
    cumulHorizClassTranspositionGroup n =
      ⨆ m ∈ Set.Icc 2 n, horizontalClassTranspositionGroup m := rfl

@[simp]
theorem cumulHorizClassTranspositionGroup_zero :
    cumulHorizClassTranspositionGroup 0 = ⊥ := by simp [cumulHorizClassTranspositionGroup_def]

@[simp]
theorem cumulHorizClassTranspositionGroup_one :
    cumulHorizClassTranspositionGroup 1 = ⊥ := by simp [cumulHorizClassTranspositionGroup_def]

/-- For every `m ≤ n`, `horizontalClassTranspositionGroup m ≤ cumulHorizClassTranspositionGroup n`.
-/
theorem horizontalClassTranspositionGroup_le_cumul {m n : ℕ} (hmn : m ≤ n) :
    horizontalClassTranspositionGroup m ≤ cumulHorizClassTranspositionGroup n := by
  by_cases hm : 2 ≤ m
  · exact le_biSup horizontalClassTranspositionGroup ⟨hm, hmn⟩
  · have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> simp

/-- `cumulHorizClassTranspositionGroup` is monotone in `n`. -/
theorem cumulHorizClassTranspositionGroup_mono :
    Monotone cumulHorizClassTranspositionGroup := by
  intro m n hmn
  rw [cumulHorizClassTranspositionGroup_def, cumulHorizClassTranspositionGroup_def]
  exact iSup₂_le fun k hk ↦ le_biSup horizontalClassTranspositionGroup ⟨hk.1, hk.2.trans hmn⟩

/-- Recursive step $CT_{(n+1)} = CT_{(n)} \sqcup CT_{n+1}$. -/
theorem cumulHorizClassTranspositionGroup_succ (n : ℕ) :
    cumulHorizClassTranspositionGroup (n + 1) =
      cumulHorizClassTranspositionGroup n ⊔ horizontalClassTranspositionGroup (n + 1) := by
  apply le_antisymm
  · rw [cumulHorizClassTranspositionGroup_def]
    refine iSup₂_le fun m hm ↦ ?_
    rcases eq_or_lt_of_le hm.2 with rfl | hlt
    · exact le_sup_right
    · exact le_sup_of_le_left (horizontalClassTranspositionGroup_le_cumul (Nat.lt_succ_iff.mp hlt))
  · exact sup_le (cumulHorizClassTranspositionGroup_mono (Nat.le_succ n))
      (horizontalClassTranspositionGroup_le_cumul le_rfl)

/-- Every cumulative horizontal group `CT_{(n)}` lies in `CT(ℤ)`. -/
theorem cumulHorizClassTranspositionGroup_le_classTranspositionGroup (n : ℕ) :
    cumulHorizClassTranspositionGroup n ≤ classTranspositionGroup := by
  rw [cumulHorizClassTranspositionGroup_def]
  exact iSup₂_le fun m _ ↦ horizontalClassTranspositionGroup_le_classTranspositionGroup m

end Equiv.Perm

/-! ### 4. Block intervals $R^k_n$, prefix blocks $R^{[k]}_n$, and synchronous action -/

namespace Int

/-- Block interval $R^k_n = \{k n, k n + 1, \dots, k n + n - 1\} \subseteq \mathbb{Z}$. -/
def blockInterval (n : ℕ) (k : ℤ) : Set ℤ :=
  {z : ℤ | k * (n : ℤ) ≤ z ∧ z < (k + 1) * (n : ℤ)}

theorem blockInterval_def (n : ℕ) (k : ℤ) :
    blockInterval n k = {z : ℤ | k * (n : ℤ) ≤ z ∧ z < (k + 1) * (n : ℤ)} := rfl

@[simp, grind =]
theorem mem_blockInterval_iff {n : ℕ} {k z : ℤ} :
    z ∈ blockInterval n k ↔ k * (n : ℤ) ≤ z ∧ z < (k + 1) * (n : ℤ) := Iff.rfl

@[simp]
theorem blockInterval_zero_left (k : ℤ) : blockInterval 0 k = ∅ := by ext z; simp

/-- For `0 < n`, `z ∈ Int.blockInterval n k` iff `z / n = k`. -/
theorem mem_blockInterval_iff_ediv {n : ℕ} (hn : 0 < n) {k z : ℤ} :
    z ∈ blockInterval n k ↔ z / (n : ℤ) = k := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hq := Int.mul_ediv_add_emod z (n : ℤ)
  have hr0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_pos.ne'
  have hrn : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn_pos
  rw [mem_blockInterval_iff]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ by nlinarith, fun h ↦ by subst h; constructor <;> nlinarith⟩

/-- Distinct block indices `k : ℤ` give pairwise disjoint intervals `R^k_n`. -/
theorem pairwiseDisjoint_blockInterval (n : ℕ) :
    Set.PairwiseDisjoint Set.univ (blockInterval n) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hz₁
  · rw [mem_blockInterval_iff_ediv hn] at hz₁ hz₂; exact hne (hz₁.symm.trans hz₂)

/-- For `0 < n`, the block intervals `R^k_n` (`k : ℤ`) cover `ℤ`. -/
theorem iUnion_blockInterval {n : ℕ} (hn : 0 < n) :
    ⋃ k : ℤ, blockInterval n k = Set.univ := by
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨z / (n : ℤ), (mem_blockInterval_iff_ediv hn).mpr rfl⟩

/-- Canonical bijection `Fin n ≃ Int.blockInterval n k` sending `s ↦ k * n + s`. -/
def blockIntervalEquivFin (n : ℕ) (k : ℤ) : Fin n ≃ blockInterval n k where
  toFun s := ⟨k * (n : ℤ) + (s : ℤ), by
    rw [mem_blockInterval_iff, add_mul, one_mul]
    have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
    have hsn : (s : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr s.isLt
    exact ⟨by linarith, by linarith⟩⟩
  invFun z := ⟨(z.val - k * (n : ℤ)).toNat, by
    obtain ⟨hlo, hhi⟩ := (mem_blockInterval_iff).mp z.property; rw [add_mul, one_mul] at hhi; omega⟩
  left_inv s := Fin.ext (by dsimp only; omega)
  right_inv z := Subtype.ext (by
    obtain ⟨hlo, _⟩ := (mem_blockInterval_iff).mp z.property; dsimp only; omega)

@[simp, grind =]
theorem blockIntervalEquivFin_apply (n : ℕ) (k : ℤ) (s : Fin n) :
    ((blockIntervalEquivFin n k s : blockInterval n k) : ℤ) = k * (n : ℤ) + (s : ℤ) := rfl

@[simp, grind =]
theorem blockIntervalEquivFin_symm_apply_val (n : ℕ) (k : ℤ) (z : blockInterval n k) :
    (((blockIntervalEquivFin n k).symm z : Fin n) : ℕ) = (z.val - k * (n : ℤ)).toNat := rfl

/-- Signed integer evaluation of `(Int.blockIntervalEquivFin n k).symm`. -/
theorem blockIntervalEquivFin_symm_apply_cast (n : ℕ) (k : ℤ) (z : blockInterval n k) :
    (((blockIntervalEquivFin n k).symm z : Fin n) : ℤ) = z.val - k * (n : ℤ) := by
  obtain ⟨hlo, _⟩ := (mem_blockInterval_iff).mp z.property
  rw [blockIntervalEquivFin_symm_apply_val]; omega

/-- The prefix block $R^{[k]}_n = \{0, 1, \dots, k n - 1\} \subseteq \mathbb{Z}$. -/
def prefixBlocks (n k : ℕ) : Set ℤ :=
  {z : ℤ | 0 ≤ z ∧ z < ((k * n : ℕ) : ℤ)}

theorem prefixBlocks_def (n k : ℕ) :
    prefixBlocks n k = {z : ℤ | 0 ≤ z ∧ z < ((k * n : ℕ) : ℤ)} := rfl

@[simp, grind =]
theorem mem_prefixBlocks_iff {n k : ℕ} {z : ℤ} :
    z ∈ prefixBlocks n k ↔ 0 ≤ z ∧ z < ((k * n : ℕ) : ℤ) := Iff.rfl

@[simp]
theorem prefixBlocks_zero_left (k : ℕ) : prefixBlocks 0 k = ∅ := by ext z; simp

@[simp]
theorem prefixBlocks_zero_right (n : ℕ) : prefixBlocks n 0 = ∅ := by ext z; simp

theorem prefixBlocks_comm (n k : ℕ) : prefixBlocks n k = prefixBlocks k n := by
  simp only [prefixBlocks_def, Nat.mul_comm]

/-- Union decomposition $R^{[k]}_n = \bigcup_{i \in \mathrm{Fin}\,k} R^i_n$. -/
theorem prefixBlocks_eq_iUnion (n k : ℕ) :
    prefixBlocks n k = ⋃ i : Fin k, blockInterval n (i : ℤ) := by
  ext z; simp only [mem_prefixBlocks_iff, Set.mem_iUnion, mem_blockInterval_iff]
  constructor
  · rintro ⟨hz0, hzk⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.mul_zero] at hzk; omega
    · have hq := Int.mul_ediv_add_emod z (n : ℤ)
      have hr0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have hdiv0 : 0 ≤ z / (n : ℤ) := Int.ediv_nonneg hz0 (by omega)
      have hkn : (z / (n : ℤ)) * (n : ℤ) < (k : ℤ) * (n : ℤ) := by push_cast at hzk; linarith
      have hi_lt : (z / (n : ℤ)).toNat < k := by
        have : z / (n : ℤ) < (k : ℤ) := by nlinarith
        omega
      refine ⟨⟨(z / (n : ℤ)).toNat, hi_lt⟩, ?_⟩
      have hcast : ((⟨(z / (n : ℤ)).toNat, hi_lt⟩ : Fin k) : ℤ) = z / (n : ℤ) := by simp; omega
      rw [hcast]; exact mem_blockInterval_iff.mp ((mem_blockInterval_iff_ediv hn).mpr rfl)
  · rintro ⟨i, hlo, hhi⟩
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
    have hin : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
    have hik : (i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast i.isLt
    refine ⟨by nlinarith, ?_⟩; push_cast; nlinarith

/-- For `0 < k`, $R^{[k]}_n = \bigcup_{i = 0}^{k - 1} R^i_n$. -/
theorem prefixBlocks_eq_biUnion_Icc {n k : ℕ} (hk : 0 < k) :
    prefixBlocks n k = ⋃ i ∈ Finset.Icc 0 (k - 1), blockInterval n (i : ℤ) := by
  rw [prefixBlocks_eq_iUnion]; ext z; simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, ⟨Nat.zero_le _, Nat.le_sub_one_of_lt i.isLt⟩, hi⟩,
    fun ⟨i, ⟨_, hi⟩, hz⟩ ↦ ⟨⟨i, by omega⟩, hz⟩⟩

/-- Identification $R^{[k]}_n = R^0_{k n}$. -/
theorem prefixBlocks_eq_blockInterval_zero (n k : ℕ) :
    prefixBlocks n k = blockInterval (k * n) 0 := by ext z; simp

/-- Canonical bijection `Fin (k * n) ≃ Int.prefixBlocks n k` sending `s ↦ (s : ℤ)`. -/
def prefixBlocksEquivFin (n k : ℕ) : Fin (k * n) ≃ prefixBlocks n k where
  toFun s := ⟨(s : ℤ), Int.natCast_nonneg _, Int.ofNat_lt.mpr s.isLt⟩
  invFun z := ⟨z.val.toNat, by obtain ⟨_, _⟩ := (mem_prefixBlocks_iff).mp z.property; omega⟩
  left_inv s := Fin.ext (Int.toNat_natCast s.val)
  right_inv z := Subtype.ext (Int.toNat_of_nonneg ((mem_prefixBlocks_iff).mp z.property).1)

@[simp, grind =]
theorem prefixBlocksEquivFin_apply (n k : ℕ) (s : Fin (k * n)) :
    ((prefixBlocksEquivFin n k s : prefixBlocks n k) : ℤ) = (s : ℤ) := rfl

@[simp, grind =]
theorem prefixBlocksEquivFin_symm_apply_val (n k : ℕ) (z : prefixBlocks n k) :
    (((prefixBlocksEquivFin n k).symm z : Fin (k * n)) : ℕ) = z.val.toNat := rfl

/-- Signed integer evaluation of `(Int.prefixBlocksEquivFin n k).symm`. -/
theorem prefixBlocksEquivFin_symm_apply_cast (n k : ℕ) (z : prefixBlocks n k) :
    (((prefixBlocksEquivFin n k).symm z : Fin (k * n)) : ℤ) = z.val := by
  rw [prefixBlocksEquivFin_symm_apply_val]
  exact Int.toNat_of_nonneg ((mem_prefixBlocks_iff).mp z.property).1

end Int

namespace Equiv.Perm

/-- Synchronous translation invariance of `horizontalClassTranspositionGroup n`:
$g(k n + z) = k n + g(z)$ for all `k, z : ℤ`. -/
theorem horizClassTranspositionGroup_sync_apply_int {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (k z : ℤ) :
    g (k * (n : ℤ) + z) = k * (n : ℤ) + g z := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem _ hσ =>
    rcases hσ with ⟨⟨r₁, r₂⟩, rfl⟩; exact horizClassTransposition_add_mul_right n r₁ r₂ k z
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Perm.mul_apply, Perm.mul_apply, ih₂, ih₁]
  | inv g _ ih => apply g.injective; simpa using (ih (g⁻¹ z)).symm

/-- Synchronous action of `horizontalClassTranspositionGroup n`:
$g(k n + s) = k n + g(s)$ for `k : ℤ` and `s : Fin n`. -/
theorem horizClassTranspositionGroup_sync_apply {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (k : ℤ) (s : Fin n) :
    g (k * (n : ℤ) + (s : ℤ)) = k * (n : ℤ) + g (s : ℤ) :=
  horizClassTranspositionGroup_sync_apply_int hg k (s : ℤ)

/-- Every `g ∈ horizontalClassTranspositionGroup n` preserves `· / n`. -/
theorem horizClassTranspositionGroup_ediv_eq {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (z : ℤ) :
    g z / (n : ℤ) = z / (n : ℤ) := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem _ hσ => rcases hσ with ⟨⟨r₁, r₂⟩, rfl⟩; exact horizClassTransposition_ediv n r₁ r₂ z
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Perm.mul_apply, ih₁, ih₂]
  | inv g _ ih => simpa using (ih (g⁻¹ z)).symm

/-- Every `g ∈ horizontalClassTranspositionGroup n` stabilizes each block interval `R^k_n`. -/
theorem mem_blockInterval_of_mem_horizClassTranspositionGroup {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (k z : ℤ) :
    g z ∈ Int.blockInterval n k ↔ z ∈ Int.blockInterval n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Int.blockInterval_zero_left]
  · rw [Int.mem_blockInterval_iff_ediv hn, Int.mem_blockInterval_iff_ediv hn,
      horizClassTranspositionGroup_ediv_eq hg z]

/-- For `g ∈ horizontalClassTranspositionGroup n` and `s : Fin n`, `0 ≤ g s ∧ g s < n`. -/
theorem horizClassTranspositionGroup_apply_fin_bounds {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (s : Fin n) :
    0 ≤ g (s : ℤ) ∧ g (s : ℤ) < (n : ℤ) := by
  have hs : (s : ℤ) ∈ Int.blockInterval n 0 :=
    ⟨by simp, by simp [s.isLt]⟩
  have hgs := (mem_blockInterval_of_mem_horizClassTranspositionGroup hg 0 (s : ℤ)).mpr hs
  rw [Int.mem_blockInterval_iff] at hgs
  simp only [zero_mul, zero_add, one_mul] at hgs
  exact hgs

/-- Every `g ∈ horizontalClassTranspositionGroup n` stabilizes the prefix block `R^{[k]}_n`. -/
theorem mem_prefixBlocks_of_mem_horizClassTranspositionGroup {n : ℕ} {g : Perm ℤ}
    (hg : g ∈ horizontalClassTranspositionGroup n) (k : ℕ) (z : ℤ) :
    g z ∈ Int.prefixBlocks n k ↔ z ∈ Int.prefixBlocks n k := by
  rw [Int.prefixBlocks_eq_iUnion]
  simp only [Set.mem_iUnion, mem_blockInterval_of_mem_horizClassTranspositionGroup hg]

/-! ### 5. Restriction isomorphisms (`CT^k_n`, `CT^{[k]}_n`) and divisibility inclusions -/

/-- Restriction homomorphism `horizontalClassTranspositionGroup n →* Perm (Fin n)` on `R^k_n`. -/
def blockRestrictHom (n : ℕ) (k : ℤ) :
    horizontalClassTranspositionGroup n →* Perm (Fin n) where
  toFun g := (Int.blockIntervalEquivFin n k).symm.permCongrHom
    (g.val.subtypePerm fun z ↦ mem_blockInterval_of_mem_horizClassTranspositionGroup g.property k z)
  map_one' := by ext s; simp
  map_mul' _ _ := by ext s; simp

theorem blockRestrictHom_apply_cast (n : ℕ) (k : ℤ)
    (g : horizontalClassTranspositionGroup n) (s : Fin n) :
    ((blockRestrictHom n k g s : Fin n) : ℤ) = g.val (k * (n : ℤ) + (s : ℤ)) - k * (n : ℤ) :=
  Int.blockIntervalEquivFin_symm_apply_cast n k ⟨g.val (k * (n : ℤ) + (s : ℤ)), _⟩

/-- Independence of `blockRestrictHom n k` from `k : ℤ`. -/
theorem blockRestrictHom_eq_zero (n : ℕ) (k : ℤ) :
    blockRestrictHom n k = blockRestrictHom n 0 := by
  ext g s
  have h1 := blockRestrictHom_apply_cast n k g s
  have h0 := blockRestrictHom_apply_cast n 0 g s
  rw [horizClassTranspositionGroup_sync_apply g.property k s] at h1
  simp only [zero_mul, zero_add, sub_zero] at h0
  exact Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast]; linarith)

@[simp]
theorem blockRestrictHom_horizClassTransposition (n : ℕ) (k : ℤ) (r₁ r₂ : Fin n) :
    blockRestrictHom n k
        ⟨horizClassTransposition n r₁ r₂,
          horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩ =
      Equiv.swap r₁ r₂ := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]; rw [blockRestrictHom_apply_cast]
  dsimp only
  by_cases h₁ : s = r₁
  · subst h₁; rw [horizClassTransposition_apply_mul_add, Equiv.swap_apply_left]; ring
  · by_cases h₂ : s = r₂
    · subst h₂; rw [horizClassTransposition_comm, horizClassTransposition_apply_mul_add,
        Equiv.swap_apply_right]; ring
    · have hm : ∀ r : Fin n, s ≠ r → (k * (n : ℤ) + (s : ℤ)) % (n : ℤ) ≠ (r : ℤ) :=
        fun r hr h ↦ hr <| Fin.ext <| Int.ofNat.inj <| by
          rwa [add_comm, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.isLt)] at h
      rw [horizClassTransposition_apply_of_emod_ne (hm r₁ h₁) (hm r₂ h₂),
        Equiv.swap_apply_of_ne_of_ne h₁ h₂]; ring

/-- The restricted group $CT^k_n = \mathrm{range}(\rho^k_n) \le \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def blockRestrictGroup (n : ℕ) (k : ℤ) : Subgroup (Perm (Fin n)) :=
  (blockRestrictHom n k).range

theorem blockRestrictGroup_def (n : ℕ) (k : ℤ) :
    blockRestrictGroup n k = (blockRestrictHom n k).range := rfl

/-- For every `n : ℕ` and `k : ℤ`, `blockRestrictHom n k` is bijective. -/
theorem blockRestrictHom_bijective (n : ℕ) (k : ℤ) :
    Function.Bijective (blockRestrictHom n k) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; rintro g hg; rw [MonoidHom.mem_ker] at hg
    apply Subgroup.mem_bot.mpr; ext z; simp only [Subgroup.coe_one, Perm.one_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hg1 : g.val = 1 := by simpa [horizontalClassTranspositionGroup_zero] using g.property
      rw [hg1, Perm.one_apply]
    · have hq := Int.mul_ediv_add_emod z (n : ℤ)
      have hr0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have hrn : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hn)
      let s : Fin n := ⟨(z % (n : ℤ)).toNat, by omega⟩
      have hs_cast : (s : ℤ) = z % (n : ℤ) := by simp [s]; omega
      have hsync := horizClassTranspositionGroup_sync_apply g.property (z / (n : ℤ)) s
      have hval := blockRestrictHom_apply_cast n k g s
      rw [hg] at hval; change (s : ℤ) = g.val (k * (n : ℤ) + (s : ℤ)) - k * (n : ℤ) at hval
      have hk := horizClassTranspositionGroup_sync_apply g.property k s
      have hgs : g.val (s : ℤ) = (s : ℤ) := by linarith
      rw [hgs] at hsync
      have hz_eq : z = z / (n : ℤ) * (n : ℤ) + (s : ℤ) := by rw [mul_comm, hs_cast]; exact hq.symm
      rw [hz_eq, hsync]
  · rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨r₁, r₂, _, rfl⟩
    exact ⟨⟨horizClassTransposition n r₁ r₂,
      horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩,
      blockRestrictHom_horizClassTransposition n k r₁ r₂⟩

/-- For every `n : ℕ` and `k : ℤ`, `CT^k_n = ⊤`. -/
@[simp]
theorem blockRestrictGroup_eq_top (n : ℕ) (k : ℤ) : blockRestrictGroup n k = ⊤ := by
  rw [blockRestrictGroup_def, MonoidHom.range_eq_top]; exact (blockRestrictHom_bijective n k).2

/-- Group isomorphism $CT_n \simeq* \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
noncomputable def horizClassTranspositionGroupMulEquivPerm (n : ℕ) :
    horizontalClassTranspositionGroup n ≃* Perm (Fin n) :=
  MulEquiv.ofBijective (blockRestrictHom n 0) (blockRestrictHom_bijective n 0)

/-- Group isomorphism $CT_n \simeq* CT^k_n$ for every $k \in \mathbb{Z}$. -/
noncomputable def horizClassTranspositionGroupMulEquivBlockRestrict (n : ℕ) (k : ℤ) :
    horizontalClassTranspositionGroup n ≃* blockRestrictGroup n k :=
  (blockRestrictHom n k).ofInjective (blockRestrictHom_bijective n k).1

/-- Group isomorphism $CT^k_n \simeq* \mathrm{Perm}(\mathrm{Fin}\,n)$ for $k \in \mathbb{Z}$. -/
noncomputable def blockRestrictGroupMulEquivPerm (n : ℕ) (k : ℤ) :
    blockRestrictGroup n k ≃* Perm (Fin n) :=
  (horizClassTranspositionGroupMulEquivBlockRestrict n k).symm.trans
    (horizClassTranspositionGroupMulEquivPerm n)

private lemma noncommProd_eq_of_partition {α ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Perm α) (g : Perm α) (idx : α → ι)
    (hs : (s : _root_.Set ι).Pairwise fun i j ↦ Commute (f i) (f j))
    (hpres : ∀ x, idx (g x) = idx x)
    (hfix : ∀ i ∈ s, ∀ x, idx x ≠ i → f i x = x)
    (hmatch : ∀ i ∈ s, ∀ x, idx x = i → f i x = g x)
    (x : α) :
    s.noncommProd f hs x = if idx x ∈ s then g x else x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : (s : _root_.Set ι).Pairwise fun i j ↦ Commute (f i) (f j) :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.noncommProd_insert_of_notMem s a f hs ha, Perm.mul_apply,
      ih hs' (fun i hi ↦ hfix i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hmatch i (Finset.mem_insert_of_mem hi))]
    by_cases hxs : idx x ∈ s
    · have hxa : idx (g x) ≠ a := by rw [hpres]; exact fun h ↦ ha (h ▸ hxs)
      simp only [hxs, Finset.mem_insert, or_true, ↓reduceIte]
      exact hfix a (Finset.mem_insert_self a s) (g x) hxa
    · by_cases hxa : idx x = a
      · simp only [hxs, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hxa ▸ h) (fun h' ↦ by simp at h')]
        exact hmatch a (Finset.mem_insert_self a s) x hxa
      · simp only [Finset.mem_insert, hxa, hxs, or_self, ↓reduceIte]
        exact hfix a (Finset.mem_insert_self a s) x hxa

/-- The **synchronous swap** on `Fin (k * n)` swapping $i n + r_1 \leftrightarrow i n + r_2$
for all $0 \le i < k$ and fixing all other elements. -/
def syncSwap (n k : ℕ) (r₁ r₂ : Fin n) : Perm (Fin (k * n)) :=
  (finProdFinEquiv (m := k) (n := n)).permCongr
    (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.swap r₁ r₂))

theorem syncSwap_def (n k : ℕ) (r₁ r₂ : Fin n) :
    syncSwap n k r₁ r₂ =
      (finProdFinEquiv (m := k) (n := n)).permCongr
        (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.swap r₁ r₂)) := rfl

theorem syncSwap_apply_finProdFinEquiv (n k : ℕ) (r₁ r₂ : Fin n) (i : Fin k) (s : Fin n) :
    syncSwap n k r₁ r₂ (finProdFinEquiv (i, s)) = finProdFinEquiv (i, Equiv.swap r₁ r₂ s) := by
  simp [syncSwap_def]

@[simp]
theorem syncSwap_self (n k : ℕ) (r : Fin n) : syncSwap n k r r = 1 := by
  ext x; obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [syncSwap_apply_finProdFinEquiv, Equiv.swap_self]; rfl

theorem syncSwap_comm (n k : ℕ) (r₁ r₂ : Fin n) :
    syncSwap n k r₁ r₂ = syncSwap n k r₂ r₁ := by
  simp [syncSwap_def, Equiv.swap_comm]

@[simp]
theorem syncSwap_mul_self (n k : ℕ) (r₁ r₂ : Fin n) :
    syncSwap n k r₁ r₂ * syncSwap n k r₁ r₂ = 1 := by
  refine Equiv.ext fun x ↦ ?_
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [Perm.mul_apply, syncSwap_apply_finProdFinEquiv, syncSwap_apply_finProdFinEquiv,
    Equiv.swap_apply_self, Perm.one_apply]

@[simp]
theorem syncSwap_inv (n k : ℕ) (r₁ r₂ : Fin n) :
    (syncSwap n k r₁ r₂)⁻¹ = syncSwap n k r₁ r₂ :=
  inv_eq_iff_mul_eq_one.mpr (syncSwap_mul_self n k r₁ r₂)

@[simp]
theorem syncSwap_sq (n k : ℕ) (r₁ r₂ : Fin n) : syncSwap n k r₁ r₂ ^ 2 = 1 := by
  rw [sq, syncSwap_mul_self]

@[simp, grind =]
theorem syncSwap_apply_left (n k : ℕ) (r₁ r₂ : Fin n) (i : Fin k)
    (h₁ : i.val * n + r₁.val < k * n) :
    syncSwap n k r₁ r₂ ⟨i.val * n + r₁.val, h₁⟩ =
      ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩ := by
  have heq : (⟨i.val * n + r₁.val, h₁⟩ : Fin (k * n)) = finProdFinEquiv (i, r₁) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  rw [heq, syncSwap_apply_finProdFinEquiv, Equiv.swap_apply_left]
  exact Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])

@[simp, grind =]
theorem syncSwap_apply_right (n k : ℕ) (r₁ r₂ : Fin n) (i : Fin k)
    (h₂ : i.val * n + r₂.val < k * n) :
    syncSwap n k r₁ r₂ ⟨i.val * n + r₂.val, h₂⟩ =
      ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩ := by
  rw [syncSwap_comm, syncSwap_apply_left]

/-- `syncSwap` fixes elements whose residue modulo `n` differs from `r₁` and `r₂`. -/
theorem syncSwap_apply_of_mod_ne {n k : ℕ} {r₁ r₂ : Fin n} {x : Fin (k * n)}
    (h₁ : x.val % n ≠ r₁.val) (h₂ : x.val % n ≠ r₂.val) :
    syncSwap n k r₁ r₂ x = x := by
  have hx : x = finProdFinEquiv (x.divNat, x.modNat) :=
    (finProdFinEquiv.apply_symm_apply x).symm
  conv_lhs => rw [hx]
  rw [syncSwap_apply_finProdFinEquiv]
  have hm1 : x.modNat ≠ r₁ := fun h ↦ h₁ (by simpa [Fin.ext_iff] using h)
  have hm2 : x.modNat ≠ r₂ := fun h ↦ h₂ (by simpa [Fin.ext_iff] using h)
  rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2, ← hx]

private lemma syncSwap_divNat_eq {n k : ℕ} (r : Fin n) (i : Fin k)
    (h : i.val * n + r.val < k * n) :
    (⟨i.val * n + r.val, h⟩ : Fin (k * n)).divNat = i := by
  apply Fin.ext; simp only [Fin.divNat]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ r.pos,
    Nat.div_eq_of_lt r.isLt, zero_add]

theorem syncSwap_pairwise_commute (n k : ℕ) (r₁ r₂ : Fin n) :
    (↑(Finset.univ : Finset (Fin k)) : _root_.Set (Fin k)).Pairwise fun i j ↦ Commute
      (Equiv.swap
        (⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩ : Fin (k * n))
        ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩)
      (Equiv.swap
        (⟨j.val * n + r₁.val, by have := j.isLt; have := r₁.isLt; nlinarith⟩ : Fin (k * n))
        ⟨j.val * n + r₂.val, by have := j.isLt; have := r₂.isLt; nlinarith⟩) := by
  intro i _ j _ hij; apply Perm.Disjoint.commute; intro x
  by_cases hxi : x.divNat = i
  · right; apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> apply hij <;>
      rw [← hxi, h, syncSwap_divNat_eq]
  · left; apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> apply hxi <;>
      rw [h, syncSwap_divNat_eq]

/-- Decomposition of `syncSwap n k r₁ r₂` as the noncommutative `Finset` product of pairwise
disjoint transpositions `(i * n + r₁, i * n + r₂)` over `i : Fin k`. -/
theorem syncSwap_eq_finset_prod (n k : ℕ) (r₁ r₂ : Fin n) :
    syncSwap n k r₁ r₂ =
      (Finset.univ : Finset (Fin k)).noncommProd
        (fun i ↦ Equiv.swap
          (⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩ : Fin (k * n))
          ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩)
        (syncSwap_pairwise_commute n k r₁ r₂) := by
  refine Equiv.ext fun x ↦ ?_
  let f : Fin k → Perm (Fin (k * n)) := fun i ↦ Equiv.swap
    ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩
    ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩
  have h := noncommProd_eq_of_partition (Finset.univ : Finset (Fin k)) f
    (syncSwap n k r₁ r₂) Fin.divNat (syncSwap_pairwise_commute n k r₁ r₂)
    (fun y ↦ by
      obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective y
      rw [syncSwap_apply_finProdFinEquiv]
      exact (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, Equiv.swap r₁ r₂ s))).trans
        (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, s))).symm)
    (fun i _ y hy ↦ by
      dsimp only [f]; apply Equiv.swap_apply_of_ne_of_ne <;> intro heq <;> apply hy <;>
        rw [heq, syncSwap_divNat_eq])
    (fun i _ y hy ↦ by
      dsimp only [f]
      have hy_eq : y = finProdFinEquiv (i, y.modNat) := by
        rw [← hy]; exact (finProdFinEquiv.apply_symm_apply y).symm
      rw [hy_eq, syncSwap_apply_finProdFinEquiv]
      have h_eq1 : finProdFinEquiv (i, r₁) =
          ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩ :=
        Fin.ext (by change r₁.val + n * i.val = i.val * n + r₁.val; ac_rfl)
      have h_eq2 : finProdFinEquiv (i, r₂) =
          ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩ :=
        Fin.ext (by change r₂.val + n * i.val = i.val * n + r₂.val; ac_rfl)
      rcases eq_or_ne y.modNat r₁ with h1 | h1
      · rw [h1, Equiv.swap_apply_left, h_eq1, h_eq2, Equiv.swap_apply_left]
      · rcases eq_or_ne y.modNat r₂ with h2 | h2
        · rw [h2, Equiv.swap_apply_right, h_eq2, h_eq1, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          apply Equiv.swap_apply_of_ne_of_ne <;> intro heq
          · apply h1; apply Fin.ext; have hm := congrArg (fun z : Fin (k * n) ↦ z.val % n) heq
            change (y.modNat.val + n * i.val) % n = (i.val * n + r₁.val) % n at hm
            rw [Nat.mul_comm i.val n, Nat.add_comm (n * i.val) r₁.val,
              Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt y.modNat.isLt, Nat.mod_eq_of_lt r₁.isLt] at hm
            exact hm
          · apply h2; apply Fin.ext; have hm := congrArg (fun z : Fin (k * n) ↦ z.val % n) heq
            change (y.modNat.val + n * i.val) % n = (i.val * n + r₂.val) % n at hm
            rw [Nat.mul_comm i.val n, Nat.add_comm (n * i.val) r₂.val,
              Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt y.modNat.isLt, Nat.mod_eq_of_lt r₂.isLt] at hm
            exact hm)
    x
  simpa using h.symm

/-- Prefix restriction homomorphism `horizontalClassTranspositionGroup n →* Perm (Fin (k * n))`
on $R^{[k]}_n = \bigcup_{i=0}^{k-1} R^i_n$ (`0 < k`). -/
def prefixRestrictHom (n k : ℕ) (hk : 0 < k) :
    horizontalClassTranspositionGroup n →* Perm (Fin (k * n)) where
  toFun g := (Int.prefixBlocksEquivFin n k).symm.permCongrHom
    (g.val.subtypePerm fun z ↦ by
      rw [Int.prefixBlocks_eq_biUnion_Icc hk]
      simp only [Set.mem_iUnion, mem_blockInterval_of_mem_horizClassTranspositionGroup g.property])
  map_one' := by ext s; simp
  map_mul' _ _ := by ext s; simp

theorem prefixRestrictHom_apply_cast (n k : ℕ) (hk : 0 < k)
    (g : horizontalClassTranspositionGroup n) (s : Fin (k * n)) :
    ((prefixRestrictHom n k hk g s : Fin (k * n)) : ℤ) = g.val (s : ℤ) :=
  Int.prefixBlocksEquivFin_symm_apply_cast n k ⟨g.val (s : ℤ), _⟩

/-- For `0 < k`, `prefixRestrictHom n k hk` is injective. -/
theorem prefixRestrictHom_injective (n k : ℕ) (hk : 0 < k) :
    Function.Injective (prefixRestrictHom n k hk) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; rintro g hg; rw [MonoidHom.mem_ker] at hg
  apply Subgroup.mem_bot.mpr
  suffices h0 : blockRestrictHom n 0 g = 1 from
    Subtype.ext (congrArg Subtype.val
      ((blockRestrictHom_bijective n 0).1 (h0.trans (map_one _).symm)))
  ext s
  have hlt : (s : ℕ) < k * n := by have : 1 ≤ k := hk; nlinarith [s.isLt]
  have hval := prefixRestrictHom_apply_cast n k hk g ⟨s.val, hlt⟩
  simp only [hg, Perm.one_apply, Fin.val_mk] at hval
  have hb := blockRestrictHom_apply_cast n 0 g s
  simp only [zero_mul, zero_add, sub_zero] at hb
  exact Int.ofNat.inj (hb.trans hval.symm)

@[simp]
theorem prefixRestrictHom_horizClassTransposition_eq_syncSwap (n k : ℕ) (hk : 0 < k)
    (r₁ r₂ : Fin n) :
    prefixRestrictHom n k hk
        ⟨horizClassTransposition n r₁ r₂,
          horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩ =
      syncSwap n k r₁ r₂ := by
  ext s; obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [syncSwap_apply_finProdFinEquiv]; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [prefixRestrictHom_apply_cast]
  have hL_val : ((finProdFinEquiv (i, r) : Fin (k * n)) : ℤ) =
      (i : ℤ) * (n : ℤ) + (r : ℤ) := by
    change ((r.val + n * i.val : ℕ) : ℤ) = _; push_cast; ring
  have hR_val : ((finProdFinEquiv (i, Equiv.swap r₁ r₂ r) : Fin (k * n)) : ℤ) =
      (i : ℤ) * (n : ℤ) + (Equiv.swap r₁ r₂ r : ℤ) := by
    change (((Equiv.swap r₁ r₂ r).val + n * i.val : ℕ) : ℤ) = _; push_cast; ring
  dsimp only; rw [hL_val, hR_val, horizClassTransposition_add_mul_right]
  have h0 := congrArg (fun σ : Perm (Fin n) ↦ (σ r : ℤ))
    (blockRestrictHom_horizClassTransposition n 0 r₁ r₂)
  rw [blockRestrictHom_apply_cast] at h0; simp only [zero_mul, zero_add, sub_zero] at h0
  rw [← h0]

/-- The prefix restriction group $CT^{[k]}_n = \mathrm{range}(\rho^{[k]}_n)$ (`0 < k`). -/
def prefixRestrictGroup (n k : ℕ) (hk : 0 < k) : Subgroup (Perm (Fin (k * n))) :=
  (prefixRestrictHom n k hk).range

theorem prefixRestrictGroup_def (n k : ℕ) (hk : 0 < k) :
    prefixRestrictGroup n k hk = (prefixRestrictHom n k hk).range := rfl

/-- `CT^{[k]}_n` is generated by the synchronous swaps `syncSwap n k r₁ r₂`. -/
theorem prefixRestrictGroup_eq_closure_syncSwap (n k : ℕ) (hk : 0 < k) :
    prefixRestrictGroup n k hk =
      Subgroup.closure (Set.range fun p : Fin n × Fin n ↦ syncSwap n k p.1 p.2) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have hind : ∀ x (hx : x ∈ horizontalClassTranspositionGroup n),
        prefixRestrictHom n k hk ⟨x, hx⟩ ∈
          Subgroup.closure (Set.range fun p : Fin n × Fin n ↦ syncSwap n k p.1 p.2) := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem _ hσ =>
        rcases hσ with ⟨⟨r₁, r₂⟩, rfl⟩
        rw [prefixRestrictHom_horizClassTransposition_eq_syncSwap]
        exact Subgroup.subset_closure ⟨(r₁, r₂), rfl⟩
      | one => exact (Subgroup.closure _).one_mem
      | mul a b ha hb iha ihb =>
        have hm := (prefixRestrictHom n k hk).map_mul ⟨a, ha⟩ ⟨b, hb⟩
        exact hm ▸ Subgroup.mul_mem _ iha ihb
      | inv a ha iha =>
        have hi := (prefixRestrictHom n k hk).map_inv ⟨a, ha⟩
        exact hi ▸ Subgroup.inv_mem _ iha
    exact hind g.val g.property
  · rw [Subgroup.closure_le]; rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
    exact ⟨⟨horizClassTransposition n r₁ r₂,
      horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩,
      prefixRestrictHom_horizClassTransposition_eq_syncSwap n k hk r₁ r₂⟩

/-- Group isomorphism $CT_n \simeq* CT^{[k]}_n$ for every $0 < k$. -/
noncomputable def horizClassTranspositionGroupMulEquivPrefixRestrict (n k : ℕ) (hk : 0 < k) :
    horizontalClassTranspositionGroup n ≃* prefixRestrictGroup n k hk :=
  (prefixRestrictHom n k hk).ofInjective (prefixRestrictHom_injective n k hk)

/-- Group isomorphism $CT^{[k]}_n \simeq* \mathrm{Perm}(\mathrm{Fin}\,n)$ for every $0 < k$. -/
noncomputable def prefixRestrictGroupMulEquivPerm (n k : ℕ) (hk : 0 < k) :
    prefixRestrictGroup n k hk ≃* Perm (Fin n) :=
  (horizClassTranspositionGroupMulEquivPrefixRestrict n k hk).symm.trans
    (horizClassTranspositionGroupMulEquivPerm n)

private lemma horiz_block_ediv_eq {n : ℕ} (r : Fin n) (i : ℤ) :
    (i * (n : ℤ) + (r : ℤ)) / (n : ℤ) = i := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr r.pos
  rw [add_comm, Int.add_mul_ediv_right _ _ hn_pos.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt), zero_add]

private lemma horiz_mod_div_pres_of_horiz {n l : ℕ} (hl : 0 < l) (r₁ r₂ : Fin n) (z : ℤ) :
    (horizClassTransposition n r₁ r₂ z % ((l * n : ℕ) : ℤ)) / (n : ℤ) =
      (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) := by
  have hln_pos : (0 : ℤ) < ((l * n : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.mul_pos hl r₁.pos)
  have hz_decom := Int.mul_ediv_add_emod z ((l * n : ℕ) : ℤ)
  have hsync := horizClassTransposition_add_mul_right n r₁ r₂
    ((z / ((l * n : ℕ) : ℤ)) * (l : ℤ)) (z % ((l * n : ℕ) : ℤ))
  have harg : (z / ((l * n : ℕ) : ℤ)) * (l : ℤ) * (n : ℤ) + z % ((l * n : ℕ) : ℤ) = z := by
    push_cast at hz_decom ⊢; linarith
  have hr0 : 0 ≤ z % ((l * n : ℕ) : ℤ) := Int.emod_nonneg z hln_pos.ne'
  have hr_lt : z % ((l * n : ℕ) : ℤ) < ((l * n : ℕ) : ℤ) := Int.emod_lt_of_pos z hln_pos
  have hmem' := (mem_prefixBlocks_of_mem_horizClassTranspositionGroup
    (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂) l
    (z % ((l * n : ℕ) : ℤ))).mpr ⟨hr0, hr_lt⟩
  rw [Int.mem_prefixBlocks_iff] at hmem'
  have hmul_eq : (z / ((l * n : ℕ) : ℤ) * (l : ℤ)) * (n : ℤ) =
      (z / ((l * n : ℕ) : ℤ)) * ((l * n : ℕ) : ℤ) := by push_cast; ring
  rw [harg] at hsync
  rw [hsync, hmul_eq, add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt hmem'.1 hmem'.2, horizClassTransposition_ediv]

private lemma horiz_dvd_pairwise_commute {n l : ℕ} (r₁ r₂ : Fin n) :
    (↑(Finset.univ : Finset (Fin l)) : _root_.Set (Fin l)).Pairwise fun i j ↦ Commute
      (horizClassTransposition (l * n)
        ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩
        ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩)
      (horizClassTransposition (l * n)
        ⟨j.val * n + r₁.val, by have := j.isLt; have := r₁.isLt; nlinarith⟩
        ⟨j.val * n + r₂.val, by have := j.isLt; have := r₂.isLt; nlinarith⟩) := by
  intro i _ j _ hij; apply Perm.Disjoint.commute; intro z
  by_cases hzi : (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) = (i : ℤ)
  · right; apply horizClassTransposition_apply_of_emod_ne <;> intro hmod <;> apply hij <;>
      apply Fin.ext <;> apply Int.ofNat.inj <;> simp only [Int.ofNat_eq_natCast]
    · rw [← hzi, hmod]; simp only [Nat.cast_add, Nat.cast_mul]
      exact horiz_block_ediv_eq r₁ (j : ℤ)
    · rw [← hzi, hmod]; simp only [Nat.cast_add, Nat.cast_mul]
      exact horiz_block_ediv_eq r₂ (j : ℤ)
  · left; apply horizClassTransposition_apply_of_emod_ne <;> intro hmod <;> apply hzi <;>
      rw [hmod] <;> simp only [Nat.cast_add, Nat.cast_mul]
    · exact horiz_block_ediv_eq r₁ (i : ℤ)
    · exact horiz_block_ediv_eq r₂ (i : ℤ)

private lemma horizClassTransposition_eq_finset_prod_mul {n l : ℕ} (hl : 0 < l)
    (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ =
      (Finset.univ : Finset (Fin l)).noncommProd
        (fun i ↦ horizClassTransposition (l * n)
          ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩
          ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩)
        (horiz_dvd_pairwise_commute r₁ r₂) := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr r₁.pos
  have hln_pos : (0 : ℤ) < ((l * n : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.mul_pos hl r₁.pos)
  let idx : ℤ → Fin l := fun z ↦ ⟨((z % ((l * n : ℕ) : ℤ)) / (n : ℤ)).toNat, by
    have hr0 := Int.emod_nonneg z hln_pos.ne'
    have hr_lt := Int.emod_lt_of_pos z hln_pos
    have hq := Int.mul_ediv_add_emod (z % ((l * n : ℕ) : ℤ)) (n : ℤ)
    have hrn0 := Int.emod_nonneg (z % ((l * n : ℕ) : ℤ)) hn_pos.ne'
    have hd_lt : (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) < (l : ℤ) := by
      push_cast at hq hr_lt hrn0 ⊢; nlinarith
    omega⟩
  have hidx : ∀ z, (idx z : ℤ) = (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) := fun z ↦ by
    have hr0 := Int.emod_nonneg z hln_pos.ne'
    have hd0 : 0 ≤ (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) := Int.ediv_nonneg hr0 hn_pos.le
    simp only [idx]; omega
  let f : Fin l → Perm ℤ := fun i ↦ horizClassTransposition (l * n)
    ⟨i.val * n + r₁.val, by have := i.isLt; have := r₁.isLt; nlinarith⟩
    ⟨i.val * n + r₂.val, by have := i.isLt; have := r₂.isLt; nlinarith⟩
  have h := noncommProd_eq_of_partition (Finset.univ : Finset (Fin l)) f
    (horizClassTransposition n r₁ r₂) idx (horiz_dvd_pairwise_commute r₁ r₂)
    (fun z ↦ Fin.ext (Int.ofNat.inj (by
      simp only [Int.ofNat_eq_natCast]
      rw [hidx, hidx, horiz_mod_div_pres_of_horiz hl])))
    (fun i _ z hz ↦ by
      dsimp only [f]; apply horizClassTransposition_apply_of_emod_ne <;> intro hmod <;>
        apply hz <;> apply Fin.ext <;> apply Int.ofNat.inj <;>
        simp only [Int.ofNat_eq_natCast] <;> rw [hidx, hmod] <;>
        simp only [Nat.cast_add, Nat.cast_mul]
      · exact horiz_block_ediv_eq r₁ (i : ℤ)
      · exact horiz_block_ediv_eq r₂ (i : ℤ))
    (fun i _ z hz ↦ by
      have hza : (z % ((l * n : ℕ) : ℤ)) / (n : ℤ) = (i : ℤ) := by
        rw [← hidx]; exact congrArg (fun a : Fin l ↦ (a : ℤ)) hz
      have hz_ln := Int.mul_ediv_add_emod z ((l * n : ℕ) : ℤ)
      have hrem_n := Int.mul_ediv_add_emod (z % ((l * n : ℕ) : ℤ)) (n : ℤ)
      set q := z / ((l * n : ℕ) : ℤ); set r := (z % ((l * n : ℕ) : ℤ)) % (n : ℤ)
      have hzr : z = q * ((l * n : ℕ) : ℤ) + ((i : ℤ) * (n : ℤ) + r) := by rw [← hza]; linarith
      have hr_eq : z % (n : ℤ) = r := by
        rw [hzr]; push_cast
        rw [show q * ((l : ℤ) * (n : ℤ)) + ((i : ℤ) * (n : ℤ) + r) =
            r + (q * (l : ℤ) + (i : ℤ)) * (n : ℤ) by ring,
          Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.emod_nonneg _ hn_pos.ne') (Int.emod_lt_of_pos _ hn_pos)]
      have hml : z % ((l * n : ℕ) : ℤ) = (i : ℤ) * (n : ℤ) + r := by rw [← hza]; linarith
      dsimp only [f]
      by_cases h1 : r = (r₁ : ℤ)
      · have hz1 : z = ((i.val * n + r₁.val : ℕ) : ℤ) + q * ((l * n : ℕ) : ℤ) := by
          rw [hzr, h1]; push_cast; ring
        have hz1' : z = (r₁ : ℤ) + (q * (l : ℤ) + (i : ℤ)) * (n : ℤ) := by
          rw [hzr, h1]; push_cast; ring
        conv_lhs => rw [hz1]
        conv_rhs => rw [hz1']
        rw [horizClassTransposition_apply_add_mul, horizClassTransposition_apply_add_mul]
        push_cast; ring
      · by_cases h2 : r = (r₂ : ℤ)
        · have hz2 : z = ((i.val * n + r₂.val : ℕ) : ℤ) + q * ((l * n : ℕ) : ℤ) := by
            rw [hzr, h2]; push_cast; ring
          have hz2' : z = (r₂ : ℤ) + (q * (l : ℤ) + (i : ℤ)) * (n : ℤ) := by
            rw [hzr, h2]; push_cast; ring
          conv_lhs => rw [hz2]
          conv_rhs => rw [hz2']
          rw [horizClassTransposition_apply_add_mul_right,
            horizClassTransposition_apply_add_mul_right]; push_cast; ring
        · have hne : ∀ t : Fin n, r ≠ (t : ℤ) →
              z % ((l * n : ℕ) : ℤ) ≠ ((i.val * n + t.val : ℕ) : ℤ) := fun t ht heq ↦ ht <| by
            rw [hml] at heq; push_cast at heq; linarith
          rw [horizClassTransposition_apply_of_emod_ne (hne r₁ h1) (hne r₂ h2),
            horizClassTransposition_apply_of_emod_ne (hr_eq ▸ h1) (hr_eq ▸ h2)])
  ext z; simpa using (h z).symm

/-- **Divisibility inclusion**: if `0 < m` and `n ∣ m`, then `CT_n ≤ CT_m`. -/
theorem horizontalClassTranspositionGroup_le_of_dvd {n m : ℕ} (hm : 0 < m) (hdvd : n ∣ m) :
    horizontalClassTranspositionGroup n ≤ horizontalClassTranspositionGroup m := by
  obtain ⟨l, hml⟩ := hdvd
  have hn : 0 < n := Nat.pos_of_dvd_of_pos ⟨l, hml⟩ hm
  have hl : 0 < l := by
    by_contra hle
    have hl0 : l = 0 := by omega
    subst hl0
    simp only [mul_zero] at hml
    omega
  have hml' : m = l * n := by rw [hml, mul_comm]
  subst hml'
  rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
  rintro σ ⟨⟨r₁, r₂⟩, rfl⟩
  dsimp only
  rw [horizClassTransposition_eq_finset_prod_mul hl r₁ r₂]
  exact Finset.noncommProd_induction _ _ _ (· ∈ horizontalClassTranspositionGroup (l * n))
    (fun _ _ ha hb ↦ Subgroup.mul_mem _ ha hb) (Subgroup.one_mem _) fun i _ ↦
      horizClassTransposition_mem_horizClassTranspositionGroup _ _

/-- Sharpness witness for `horizontalClassTranspositionGroup_le_of_dvd`:
`2 ∣ 0` yet `CT_2 ≰ CT_0`. -/
theorem not_horizontalClassTranspositionGroup_two_le_zero :
    ¬ horizontalClassTranspositionGroup 2 ≤ horizontalClassTranspositionGroup 0 := by
  intro hle
  have hmem : horizClassTransposition 2 0 1 ∈ horizontalClassTranspositionGroup 0 :=
    hle (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)
  rw [horizontalClassTranspositionGroup_zero, Subgroup.mem_bot] at hmem
  have h0 := congrArg (fun σ : Perm ℤ ↦ σ 0) hmem
  have heval := horizClassTransposition_apply_add_mul 2 (0 : Fin 2) (1 : Fin 2) 0
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero,
    Perm.one_apply] at h0 heval
  omega

/-- **LCM inclusion**: if `0 < N` and every `m ∈ Set.Icc 2 n` divides `N`, then
`CT_{(n)} ≤ CT_N`. -/
theorem cumulHorizClassTranspositionGroup_le_horizontal_lcm {n N : ℕ}
    (hN_pos : 0 < N) (hN : ∀ m ∈ Set.Icc 2 n, m ∣ N) :
    cumulHorizClassTranspositionGroup n ≤ horizontalClassTranspositionGroup N := by
  rw [cumulHorizClassTranspositionGroup_def]
  exact iSup₂_le fun m hm ↦ horizontalClassTranspositionGroup_le_of_dvd hN_pos (hN m hm)

/-- Specialization of `cumulHorizClassTranspositionGroup_le_horizontal_lcm` to
`(Finset.Icc 2 n).lcm id`. -/
theorem cumulHorizClassTranspositionGroup_le_horizontal_finset_lcm (n : ℕ) :
    cumulHorizClassTranspositionGroup n ≤
      horizontalClassTranspositionGroup ((Finset.Icc 2 n).lcm id) := by
  refine cumulHorizClassTranspositionGroup_le_horizontal_lcm ?_ (fun m hm ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr hm))
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  change m ≠ 0
  omega

/-- Sharpness witness: `0 < N` cannot be omitted in
`cumulHorizClassTranspositionGroup_le_horizontal_lcm`. -/
theorem not_cumulHorizClassTranspositionGroup_two_le_zero :
    ¬ cumulHorizClassTranspositionGroup 2 ≤ horizontalClassTranspositionGroup 0 := fun hle ↦
  not_horizontalClassTranspositionGroup_two_le_zero
    ((horizontalClassTranspositionGroup_le_cumul (le_refl 2)).trans hle)

/-- Commuting triangle between `prefixRestrictHom n l hl`,
`horizontalClassTranspositionGroup_le_of_dvd`, and `blockRestrictHom m 0` for `m = l * n`. -/
theorem blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom {m n l : ℕ}
    (hm : 0 < m) (hl : 0 < l) (hmn : m = l * n) (g : horizontalClassTranspositionGroup n) :
    blockRestrictHom m 0
        ⟨g.val, horizontalClassTranspositionGroup_le_of_dvd hm
          ⟨l, by rw [hmn, mul_comm]⟩ g.property⟩ =
      Equiv.permCongr (finCongr hmn.symm) (prefixRestrictHom n l hl g) := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  have hL := blockRestrictHom_apply_cast m 0
    ⟨g.val, horizontalClassTranspositionGroup_le_of_dvd hm ⟨l, by rw [hmn, mul_comm]⟩ g.property⟩ s
  simp only [zero_mul, zero_add, sub_zero] at hL; rw [hL]
  have hR := prefixRestrictHom_apply_cast n l hl g (finCongr hmn s)
  simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast] at hR ⊢
  exact hR.symm

/-- Subgroup inclusion $CT^{[l]}_n \le CT^0_{l n}$ for `0 < l`. -/
theorem prefixRestrictGroup_le_blockRestrictGroup_zero (n l : ℕ) (hl : 0 < l) :
    prefixRestrictGroup n l hl ≤ blockRestrictGroup (l * n) 0 := by
  rw [blockRestrictGroup_eq_top]; exact le_top

/-- Subgroup inclusion $CT^{[l]}_n \le CT^0_m$ for `m = l * n` (`0 < l`) transported along
`Equiv.permCongr (finCongr hmn.symm)`. -/
theorem permCongr_prefixRestrictGroup_le_blockRestrictGroup_zero {m n l : ℕ}
    (hl : 0 < l) (hmn : m = l * n) :
    (prefixRestrictGroup n l hl).map (finCongr hmn.symm).permCongrHom.toMonoidHom ≤
      blockRestrictGroup m 0 := by
  rw [blockRestrictGroup_eq_top]; exact le_top

/-- Elementwise version of `permCongr_prefixRestrictGroup_le_blockRestrictGroup_zero`. -/
theorem permCongr_mem_blockRestrictGroup_zero {m n l : ℕ} (hl : 0 < l) (hmn : m = l * n)
    {g : Perm (Fin (l * n))} (hg : g ∈ prefixRestrictGroup n l hl) :
    Equiv.permCongr (finCongr hmn.symm) g ∈ blockRestrictGroup m 0 :=
  permCongr_prefixRestrictGroup_le_blockRestrictGroup_zero hl hmn (Subgroup.mem_map_of_mem _ hg)

end Equiv.Perm
