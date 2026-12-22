module

public import PaperLib.Geometry.Convex.IntegerPointTransform.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval

/-!
# Fundamental Parallelepiped Tiling, Finiteness, and Parity Filtering

This module proves the **fundamental tiling bijection** decomposing the lattice points of any
rational half-open simplicial cone $C \subseteq \mathbb{R}^d$ into integer translates of its
fundamental parallelepiped $\Pi(C) \cap \mathbb{Z}^d$, establishes finiteness of
$\Pi(C) \cap \mathbb{Z}^d$, and provides subset tiling, coordinate-parity filtering, and concrete
non-degenerate 2D witnesses.

- **Fundamental tiling bijection (`tilingEquiv`)**: every lattice point $m \in C \cap \mathbb{Z}^d$
  is uniquely written as $m = p + \sum_{j=1}^k n_j v_j$ with $p \in \Pi(C) \cap \mathbb{Z}^d$ and
  $n \in \mathbb{N}^k$.
- **Finiteness (`finite_parLatticePoints`, `parLatticeFinset`)**: every coordinate of
  $p \in \Pi(C) \cap \mathbb{Z}^d$ is bounded by $|q_i| + \sum_j |v_{j,i}|$, so
  $\Pi(C) \cap \mathbb{Z}^d$ is finite and can be packaged as a `Finset`.
- **Tiled subsets & parity filtering (`tiledSet`, `tilingEquivSubset`)**: any subset
  $P \subseteq \Pi(C) \cap \mathbb{Z}^d$ tiles
  $C.\mathrm{tiledSet}(P) \simeq P \times \mathbb{N}^k$; when every generator has even $i$-th
  coordinate, filtering $C \cap \mathbb{Z}^d$ by `Even (m i)` or `Odd (m i)` reduces to tiling the
  corresponding parity slice of $\Pi(C) \cap \mathbb{Z}^d$.
- **Concrete non-degenerate witnesses**: the 2D unimodular closed quadrant cone, the 2D
  non-unimodular index-$2$ cone $\langle (1,0), (1,2) \rangle$ with two parallelepiped points, and
  a shifted-apex half-open 2D cone with nontrivial apex and mixed openness flags.

## Main declarations

- `Convex.HalfOpenSimplicialCone.tilingMap`, `Convex.HalfOpenSimplicialCone.tilingMap_mem`,
  `Convex.HalfOpenSimplicialCone.tilingEquiv`.
- `Convex.HalfOpenSimplicialCone.finite_parLatticePoints`,
  `Convex.HalfOpenSimplicialCone.parLatticeFinset`,
  `Convex.HalfOpenSimplicialCone.mem_parLatticeFinset`.
- `Convex.HalfOpenSimplicialCone.tiledSet`,
  `Convex.HalfOpenSimplicialCone.tiledSet_parLatticePoints`,
  `Convex.HalfOpenSimplicialCone.tilingEquivSubset`.
- `Convex.HalfOpenSimplicialCone.latticePoints_even_eq_tiledSet`,
  `Convex.HalfOpenSimplicialCone.latticePoints_odd_eq_tiledSet`.
- `Convex.HalfOpenSimplicialCone.quadrantCone2`, `Convex.HalfOpenSimplicialCone.indexTwoCone2`,
  `Convex.HalfOpenSimplicialCone.shiftedHalfOpenCone2`.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Convex.HalfOpenSimplicialCone

variable {d k : ℕ}

/-! ### 1. The fundamental tiling bijection -/

/-- The tiling map `(p, n) ↦ p + ∑ j, (n j : ℤ) • C.gens j` translating a fundamental
parallelepiped lattice point `p` by a nonnegative integer combination of the ray generators. -/
def tilingMap (C : HalfOpenSimplicialCone d k) (p : C.parLatticePoints) (n : Fin k → ℕ) :
    Fin d → ℤ :=
  p.val + ∑ j, (n j : ℤ) • C.gens j

/-- Definitional unfolding of `tilingMap`. -/
theorem tilingMap_def (C : HalfOpenSimplicialCone d k) (p : C.parLatticePoints) (n : Fin k → ℕ) :
    C.tilingMap p n = p.val + ∑ j, (n j : ℤ) • C.gens j := rfl

/-- Every point `C.tilingMap p n` belongs to `C.latticePoints`. -/
theorem tilingMap_mem (C : HalfOpenSimplicialCone d k) (p : C.parLatticePoints) (n : Fin k → ℕ) :
    C.tilingMap p n ∈ C.latticePoints := by
  obtain ⟨lam, hlam, hp⟩ := p.property
  refine ⟨fun j ↦ lam j + (n j : ℝ), fun j ↦ ?_, ?_⟩
  · have hj := hlam j
    have hn : (0 : ℝ) ≤ (n j : ℝ) := Nat.cast_nonneg (n j)
    split_ifs at hj ⊢ <;> linarith
  · rw [tilingMap_def, intToReal_add, hp, intToReal_sum]
    simp only [intToReal_smul_int, Int.cast_natCast, genReal_eq_intToReal]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_smul]

/-- Existence and uniqueness of the tiling decomposition of any lattice point `m ∈ C.latticePoints`
into a fundamental parallelepiped point `p ∈ C.parLatticePoints` and nonnegative integer shifts
`n : Fin k → ℕ`. -/
theorem existsUnique_tiling (C : HalfOpenSimplicialCone d k) {m : Fin d → ℤ}
    (hm : m ∈ C.latticePoints) :
    ∃! pair : C.parLatticePoints × (Fin k → ℕ), C.tilingMap pair.1 pair.2 = m := by
  obtain ⟨lam, hlam, hm_eq⟩ := hm
  let shiftInt : Fin k → ℤ := fun j ↦ if C.isOpen j then ⌈lam j⌉ - 1 else ⌊lam j⌋
  have hshift_nonneg : ∀ j, 0 ≤ shiftInt j := by
    intro j
    have hj := hlam j
    dsimp only [shiftInt]
    split_ifs at hj ⊢
    · have h1 : (1 : ℤ) ≤ ⌈lam j⌉ := Int.ceil_pos.mpr hj
      omega
    · exact Int.floor_nonneg.mpr hj
  let n : Fin k → ℕ := fun j ↦ (shiftInt j).toNat
  have hn_cast : ∀ j, (n j : ℤ) = shiftInt j := fun j ↦ Int.toNat_of_nonneg (hshift_nonneg j)
  let p : Fin d → ℤ := m - ∑ j, (n j : ℤ) • C.gens j
  have hp_mem : p ∈ C.parLatticePoints := by
    refine ⟨fun j ↦ lam j - (n j : ℝ), fun j ↦ ?_, ?_⟩
    · have hj := hlam j
      have hnc : ((n j : ℕ) : ℝ) = (shiftInt j : ℝ) := by exact_mod_cast hn_cast j
      dsimp only
      rw [hnc]
      dsimp only [shiftInt]
      split_ifs at hj ⊢
      · push_cast
        have hlt : lam j ≤ (⌈lam j⌉ : ℝ) := Int.le_ceil (lam j)
        have hgt : (⌈lam j⌉ : ℝ) - 1 < lam j := by
          have := Int.ceil_lt_add_one (lam j)
          linarith
        exact ⟨by linarith, by linarith⟩
      · have hle : (⌊lam j⌋ : ℝ) ≤ lam j := Int.floor_le (lam j)
        have hlt : lam j < (⌊lam j⌋ : ℝ) + 1 := Int.lt_floor_add_one (lam j)
        exact ⟨by linarith, by linarith⟩
    · simp only [p, intToReal_sub, hm_eq, intToReal_sum, intToReal_smul_int, Int.cast_natCast,
        genReal_eq_intToReal]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
  refine ⟨(⟨p, hp_mem⟩, n), ?_, ?_⟩
  · simp [tilingMap_def, p]
  · rintro ⟨⟨p', hp'⟩, n'⟩ hmap
    dsimp only at hmap
    obtain ⟨lam₁, hlam₁, hp₁⟩ := hp_mem
    obtain ⟨lam₂, hlam₂, hp₂⟩ := hp'
    have hsum_eq :
        C.apex + ∑ j, (lam₁ j + (n j : ℝ)) • C.genReal j =
        C.apex + ∑ j, (lam₂ j + (n' j : ℝ)) • C.genReal j := by
      have h1 : intToReal m = C.apex + ∑ j, (lam₁ j + (n j : ℝ)) • C.genReal j := by
        have hm1 : m = p + ∑ j, (n j : ℤ) • C.gens j := by simp [p]
        rw [hm1, intToReal_add, hp₁, intToReal_sum]
        simp only [intToReal_smul_int, Int.cast_natCast, genReal_eq_intToReal, add_assoc,
          ← Finset.sum_add_distrib, add_smul]
      have h2 : intToReal m = C.apex + ∑ j, (lam₂ j + (n' j : ℝ)) • C.genReal j := by
        have hm2 : p' + ∑ j, (n' j : ℤ) • C.gens j = m := hmap
        rw [← hm2, intToReal_add, hp₂, intToReal_sum]
        simp only [intToReal_smul_int, Int.cast_natCast, genReal_eq_intToReal, add_assoc,
          ← Finset.sum_add_distrib, add_smul]
      exact h1.symm.trans h2
    have hcoord := C.coords_unique hsum_eq
    have hn_eq : n' = n := by
      ext j
      have hcj : lam₁ j + (n j : ℝ) = lam₂ j + (n' j : ℝ) := congrFun hcoord j
      have hj₁ := hlam₁ j
      have hj₂ := hlam₂ j
      have hdiff_lt : -1 < (n' j : ℝ) - (n j : ℝ) ∧ (n' j : ℝ) - (n j : ℝ) < 1 := by
        split_ifs at hj₁ hj₂ <;> constructor <;> linarith
      have hd1 : (-1 : ℤ) < (n' j : ℤ) - (n j : ℤ) := by exact_mod_cast hdiff_lt.1
      have hd2 : (n' j : ℤ) - (n j : ℤ) < (1 : ℤ) := by exact_mod_cast hdiff_lt.2
      omega
    have hp_eq : p' = p := by
      rw [tilingMap_def, hn_eq] at hmap
      have : p' = m - ∑ j, (n j : ℤ) • C.gens j := eq_sub_of_add_eq hmap
      exact this
    ext : 1
    · exact Subtype.ext hp_eq
    · exact hn_eq

/-- The **fundamental tiling bijection** `C.latticePoints ≃ C.parLatticePoints × (Fin k → ℕ)`
sending `m = p + ∑ j, n_j v_j` to `(p, n)`. -/
noncomputable def tilingEquiv (C : HalfOpenSimplicialCone d k) :
    C.latticePoints ≃ C.parLatticePoints × (Fin k → ℕ) :=
  (Equiv.ofBijective
    (fun pair : C.parLatticePoints × (Fin k → ℕ) ↦
      (⟨C.tilingMap pair.1 pair.2, C.tilingMap_mem pair.1 pair.2⟩ : C.latticePoints))
    ⟨fun ⟨p₁, n₁⟩ ⟨p₂, n₂⟩ h ↦ by
        have hm : C.tilingMap p₂ n₂ ∈ C.latticePoints := C.tilingMap_mem p₂ n₂
        have hu := C.existsUnique_tiling hm
        have h1 : C.tilingMap p₁ n₁ = C.tilingMap p₂ n₂ := congrArg Subtype.val h
        exact hu.unique h1 rfl,
      fun ⟨m, hm⟩ ↦ by
        obtain ⟨pair, hpair, _⟩ := C.existsUnique_tiling hm
        exact ⟨pair, Subtype.ext hpair⟩⟩).symm

@[simp]
theorem tilingEquiv_symm_apply (C : HalfOpenSimplicialCone d k)
    (pair : C.parLatticePoints × (Fin k → ℕ)) :
    (C.tilingEquiv.symm pair).val = C.tilingMap pair.1 pair.2 := rfl

@[simp]
theorem tilingMap_tilingEquiv (C : HalfOpenSimplicialCone d k) (m : C.latticePoints) :
    C.tilingMap (C.tilingEquiv m).1 (C.tilingEquiv m).2 = m.val := by
  have h := C.tilingEquiv.symm_apply_apply m
  exact congrArg Subtype.val h

@[simp]
theorem tilingEquiv_tilingMap (C : HalfOpenSimplicialCone d k)
    (p : C.parLatticePoints) (n : Fin k → ℕ) :
    C.tilingEquiv ⟨C.tilingMap p n, C.tilingMap_mem p n⟩ = (p, n) :=
  C.tilingEquiv.apply_symm_apply (p, n)

/-! ### 2. Finiteness of `parLatticePoints` -/

/-- Coordinate bound for every lattice point in the fundamental parallelepiped:
`|(p i : ℝ)| ≤ |C.apex i| + ∑ j, |(C.gens j i : ℝ)|`. -/
theorem abs_coord_le_of_mem_parLatticePoints (C : HalfOpenSimplicialCone d k)
    {p : Fin d → ℤ} (hp : p ∈ C.parLatticePoints) (i : Fin d) :
    |(p i : ℝ)| ≤ |C.apex i| + ∑ j, |(C.gens j i : ℝ)| := by
  obtain ⟨lam, hlam, hp_eq⟩ := hp
  have hi : (p i : ℝ) = C.apex i + ∑ j, lam j * (C.gens j i : ℝ) := by
    have := congrFun hp_eq i
    simpa [intToReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, genReal_apply] using this
  rw [hi]
  calc |C.apex i + ∑ j, lam j * (C.gens j i : ℝ)|
      ≤ |C.apex i| + |∑ j, lam j * (C.gens j i : ℝ)| := abs_add_le _ _
    _ ≤ |C.apex i| + ∑ j, |lam j * (C.gens j i : ℝ)| :=
        add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |C.apex i| + ∑ j, |(C.gens j i : ℝ)| := by
        refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
        have hj := hlam j
        have h0 : 0 ≤ lam j := by split_ifs at hj <;> linarith
        have h1 : lam j ≤ 1 := by split_ifs at hj <;> linarith
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- The set `C.parLatticePoints` of integer lattice points in the fundamental parallelepiped is
finite. -/
theorem finite_parLatticePoints (C : HalfOpenSimplicialCone d k) : C.parLatticePoints.Finite := by
  let B : Fin d → ℤ := fun i ↦ ⌈|C.apex i| + ∑ j, |(C.gens j i : ℝ)|⌉
  have hsub : C.parLatticePoints ⊆ Set.pi Set.univ fun i ↦ Set.Icc (-B i) (B i) := by
    intro p hp i _
    have hbound : |(p i : ℝ)| ≤ (B i : ℝ) :=
      (C.abs_coord_le_of_mem_parLatticePoints hp i).trans
        (Int.le_ceil (|C.apex i| + ∑ j, |(C.gens j i : ℝ)|))
    have hle : -(B i : ℝ) ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ (B i : ℝ) := abs_le.mp hbound
    exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  exact (Set.Finite.pi fun i ↦ Set.finite_Icc (-B i) (B i)).subset hsub

/-- The finite set (`Finset`) of integer lattice points in the fundamental parallelepiped of `C`. -/
noncomputable def parLatticeFinset (C : HalfOpenSimplicialCone d k) : Finset (Fin d → ℤ) :=
  C.finite_parLatticePoints.toFinset

/-- Definitional unfolding of `parLatticeFinset`. -/
theorem parLatticeFinset_def (C : HalfOpenSimplicialCone d k) :
    C.parLatticeFinset = C.finite_parLatticePoints.toFinset := rfl

@[simp, grind =]
theorem mem_parLatticeFinset (C : HalfOpenSimplicialCone d k) {p : Fin d → ℤ} :
    p ∈ C.parLatticeFinset ↔ p ∈ C.parLatticePoints :=
  Set.Finite.mem_toFinset C.finite_parLatticePoints

@[simp]
theorem coe_parLatticeFinset (C : HalfOpenSimplicialCone d k) :
    (C.parLatticeFinset : Set (Fin d → ℤ)) = C.parLatticePoints :=
  Set.Finite.coe_toFinset C.finite_parLatticePoints

/-! ### 3. Subset tiling and coordinate-parity filtering -/

/-- The subset of `ℤ^d` obtained by translating points of `P` by nonnegative integer combinations
of the ray generators of `C`. -/
def tiledSet (C : HalfOpenSimplicialCone d k) (P : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {m | ∃ p ∈ P, ∃ n : Fin k → ℕ, m = p + ∑ j, (n j : ℤ) • C.gens j}

/-- Definitional unfolding of `tiledSet`. -/
theorem tiledSet_def (C : HalfOpenSimplicialCone d k) (P : Set (Fin d → ℤ)) :
    C.tiledSet P = {m | ∃ p ∈ P, ∃ n : Fin k → ℕ, m = p + ∑ j, (n j : ℤ) • C.gens j} := rfl

@[simp, grind =]
theorem mem_tiledSet_iff (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    {m : Fin d → ℤ} :
    m ∈ C.tiledSet P ↔ ∃ p ∈ P, ∃ n : Fin k → ℕ, m = p + ∑ j, (n j : ℤ) • C.gens j := Iff.rfl

/-- Tiling the full fundamental parallelepiped lattice set recovers `C.latticePoints`. -/
@[simp]
theorem tiledSet_parLatticePoints (C : HalfOpenSimplicialCone d k) :
    C.tiledSet C.parLatticePoints = C.latticePoints := by
  ext m
  simp only [mem_tiledSet_iff]
  constructor
  · rintro ⟨p, hp, n, rfl⟩
    exact C.tilingMap_mem ⟨p, hp⟩ n
  · intro hm
    let pair := C.tilingEquiv ⟨m, hm⟩
    exact ⟨pair.1.val, pair.1.property, pair.2, (C.tilingMap_tilingEquiv ⟨m, hm⟩).symm⟩

/-- Every subset `P ⊆ C.parLatticePoints` has `C.tiledSet P ⊆ C.latticePoints`. -/
theorem tiledSet_subset_latticePoints (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints) : C.tiledSet P ⊆ C.latticePoints := by
  rintro m ⟨p, hp, n, rfl⟩
  exact C.tilingMap_mem ⟨p, hP hp⟩ n

/-- The tiling bijection restricted to any subset `P ⊆ C.parLatticePoints`:
`C.tiledSet P ≃ P × (Fin k → ℕ)`. -/
noncomputable def tilingEquivSubset (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints) : C.tiledSet P ≃ P × (Fin k → ℕ) :=
  (Equiv.ofBijective
    (fun pair : P × (Fin k → ℕ) ↦
      (⟨pair.1.val + ∑ j, (pair.2 j : ℤ) • C.gens j,
        ⟨pair.1.val, pair.1.property, pair.2, rfl⟩⟩ : C.tiledSet P))
    ⟨fun ⟨⟨p₁, hp₁⟩, n₁⟩ ⟨⟨p₂, hp₂⟩, n₂⟩ h ↦ by
        have hm : C.tilingMap ⟨p₂, hP hp₂⟩ n₂ ∈ C.latticePoints :=
          C.tilingMap_mem ⟨p₂, hP hp₂⟩ n₂
        have hu := C.existsUnique_tiling hm
        have h1 : C.tilingMap ⟨p₁, hP hp₁⟩ n₁ = C.tilingMap ⟨p₂, hP hp₂⟩ n₂ :=
          congrArg Subtype.val h
        have heq : ((⟨p₁, hP hp₁⟩ : C.parLatticePoints), n₁) = (⟨p₂, hP hp₂⟩, n₂) :=
          hu.unique h1 rfl
        have hp_eq : p₁ = p₂ := congrArg (fun x ↦ x.1.val) heq
        have hn_eq : n₁ = n₂ := congrArg Prod.snd heq
        ext : 1
        · exact Subtype.ext hp_eq
        · exact hn_eq,
      fun ⟨m, ⟨p, hp, n, hm⟩⟩ ↦ ⟨(⟨p, hp⟩, n), Subtype.ext hm.symm⟩⟩).symm

@[simp]
theorem tilingEquivSubset_symm_apply (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints) (pair : P × (Fin k → ℕ)) :
    ((C.tilingEquivSubset hP).symm pair).val = pair.1.val + ∑ j, (pair.2 j : ℤ) • C.gens j := rfl

theorem tilingEquivSubset_apply_reconstruct (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints) (m : C.tiledSet P) :
    (C.tilingEquivSubset hP m).1.val + ∑ j, ((C.tilingEquivSubset hP m).2 j : ℤ) • C.gens j =
      m.val :=
  congrArg Subtype.val ((C.tilingEquivSubset hP).symm_apply_apply m)

private lemma even_sum_smul_gen (C : HalfOpenSimplicialCone d k) {i : Fin d}
    (heven : ∀ j, Even (C.gens j i)) (n : Fin k → ℕ) :
    Even ((∑ j, (n j : ℤ) • C.gens j) i) := by
  rw [Finset.sum_apply]
  refine Finset.even_sum _ fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Even.mul_left (heven j) (n j : ℤ)

/-- **Even parity filtering**: if every ray generator of `C` has even `i`-th coordinate, then the
lattice points of `C` with even `i`-th coordinate are precisely the tiled set of the fundamental
parallelepiped lattice points with even `i`-th coordinate. -/
theorem latticePoints_even_eq_tiledSet (C : HalfOpenSimplicialCone d k) {i : Fin d}
    (heven : ∀ j, Even (C.gens j i)) :
    {m ∈ C.latticePoints | Even (m i)} =
      C.tiledSet {p ∈ C.parLatticePoints | Even (p i)} := by
  ext m
  simp only [Set.mem_ofPred_eq, mem_tiledSet_iff]
  constructor
  · rintro ⟨hm, hm_even⟩
    let pair := C.tilingEquiv ⟨m, hm⟩
    have hre : m = pair.1.val + ∑ j, (pair.2 j : ℤ) • C.gens j :=
      (C.tilingMap_tilingEquiv ⟨m, hm⟩).symm
    have hsum_even : Even ((∑ j, (pair.2 j : ℤ) • C.gens j) i) :=
      C.even_sum_smul_gen heven pair.2
    have hp_even : Even (pair.1.val i) := by
      have : Even (pair.1.val i + (∑ j, (pair.2 j : ℤ) • C.gens j) i) := by
        simpa [hre] using hm_even
      exact (Int.even_add.mp this).mpr hsum_even
    exact ⟨pair.1.val, ⟨pair.1.property, hp_even⟩, pair.2, hre⟩
  · rintro ⟨p, ⟨hp, hp_even⟩, n, rfl⟩
    refine ⟨C.tilingMap_mem ⟨p, hp⟩ n, ?_⟩
    simp only [Pi.add_apply]
    exact hp_even.add (C.even_sum_smul_gen heven n)

/-- **Odd parity filtering**: if every ray generator of `C` has even `i`-th coordinate, then the
lattice points of `C` with odd `i`-th coordinate are precisely the tiled set of the fundamental
parallelepiped lattice points with odd `i`-th coordinate. -/
theorem latticePoints_odd_eq_tiledSet (C : HalfOpenSimplicialCone d k) {i : Fin d}
    (heven : ∀ j, Even (C.gens j i)) :
    {m ∈ C.latticePoints | Odd (m i)} =
      C.tiledSet {p ∈ C.parLatticePoints | Odd (p i)} := by
  ext m
  simp only [Set.mem_ofPred_eq, mem_tiledSet_iff]
  constructor
  · rintro ⟨hm, hm_odd⟩
    let pair := C.tilingEquiv ⟨m, hm⟩
    have hre : m = pair.1.val + ∑ j, (pair.2 j : ℤ) • C.gens j :=
      (C.tilingMap_tilingEquiv ⟨m, hm⟩).symm
    have hsum_even : Even ((∑ j, (pair.2 j : ℤ) • C.gens j) i) :=
      C.even_sum_smul_gen heven pair.2
    have hp_odd : Odd (pair.1.val i) := by
      have : Odd (pair.1.val i + (∑ j, (pair.2 j : ℤ) • C.gens j) i) := by
        simpa [hre] using hm_odd
      rw [← Int.not_even_iff_odd] at this ⊢
      intro hpe
      exact this (hpe.add hsum_even)
    exact ⟨pair.1.val, ⟨pair.1.property, hp_odd⟩, pair.2, hre⟩
  · rintro ⟨p, ⟨hp, hp_odd⟩, n, rfl⟩
    refine ⟨C.tilingMap_mem ⟨p, hp⟩ n, ?_⟩
    simp only [Pi.add_apply]
    exact hp_odd.add_even (C.even_sum_smul_gen heven n)

/-! ### 4. Concrete non-degenerate witnesses -/

/-- Witness 1: the 2D unimodular closed first-quadrant cone generated by `(1, 0)` and `(0, 1)`
with apex `(0, 0)`. -/
def quadrantCone2 : HalfOpenSimplicialCone 2 2 where
  apex := 0
  gens := fun j i ↦ if j = i then 1 else 0
  isOpen := fun _ ↦ false
  linIndep := linearIndependent_of_det_ne_zero (fun j i ↦ if j = i then 1 else 0) (by
    rw [Matrix.det_fin_two]; norm_num)

/-- The 2D quadrant cone is unimodular. -/
theorem isUnimodular_quadrantCone2 : quadrantCone2.IsUnimodular := by
  rw [isUnimodular_iff, genMatrix_def, Matrix.det_fin_two]
  norm_num [quadrantCone2]

/-- The fundamental parallelepiped of the 2D quadrant cone has the single lattice point `(0, 0)`. -/
theorem parLatticePoints_quadrantCone2 : quadrantCone2.parLatticePoints = {0} := by
  rw [quadrantCone2.parLatticePoints_eq_singleton_of_isUnimodular isUnimodular_quadrantCone2 rfl]
  simp [quadrantCone2]

/-- Witness 2: the 2D non-unimodular index-$2$ closed cone generated by `(1, 0)` and `(1, 2)` with
apex `(0, 0)`. -/
def indexTwoCone2 : HalfOpenSimplicialCone 2 2 where
  apex := 0
  gens := fun j i ↦ match j, i with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 2
  isOpen := fun _ ↦ false
  linIndep := linearIndependent_of_det_ne_zero _ (by
    rw [Matrix.det_fin_two]; norm_num)

/-- The index-$2$ cone `indexTwoCone2` is not unimodular (its generator matrix has determinant `2`).
-/
theorem not_isUnimodular_indexTwoCone2 : ¬ indexTwoCone2.IsUnimodular := by
  rw [isUnimodular_iff, genMatrix_def, Matrix.det_fin_two]
  norm_num [indexTwoCone2]

/-- The fundamental parallelepiped of `indexTwoCone2` contains exactly the two lattice points
`(0, 0)` and `(1, 1)`. -/
theorem parLatticePoints_indexTwoCone2 :
    indexTwoCone2.parLatticePoints = {0, ![1, 1]} := by
  ext m
  simp only [mem_parLatticePoints_iff, mem_fundamentalParallelepiped_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, hm⟩
    have h0 : (m 0 : ℝ) = lam 0 + lam 1 := by
      have := congrFun hm 0
      simpa [indexTwoCone2, Fin.sum_univ_two] using this
    have h1 : (m 1 : ℝ) = 2 * lam 1 := by
      have := congrFun hm 1
      simpa [indexTwoCone2, Fin.sum_univ_two, mul_comm] using this
    have hl0 : 0 ≤ lam 0 ∧ lam 0 < 1 := by simpa [indexTwoCone2] using hlam 0
    have hl1 : 0 ≤ lam 1 ∧ lam 1 < 1 := by simpa [indexTwoCone2] using hlam 1
    have hm1_ge : (0 : ℤ) ≤ m 1 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m 1 : ℝ))
    have hm1_lt : m 1 < 2 := by exact_mod_cast (by linarith : (m 1 : ℝ) < (2 : ℝ))
    have hm1_cases : m 1 = 0 ∨ m 1 = 1 := by omega
    rcases hm1_cases with hm1 | hm1
    · left
      have hlam1_0 : lam 1 = 0 := by rw [hm1] at h1; norm_num at h1; linarith
      have hm0_ge : (0 : ℤ) ≤ m 0 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m 0 : ℝ))
      have hm0_lt : m 0 < 1 := by exact_mod_cast (by linarith : (m 0 : ℝ) < (1 : ℝ))
      have hm0 : m 0 = 0 := by omega
      ext i; fin_cases i <;> simp [hm0, hm1]
    · right
      have hlam1_half : lam 1 = 1 / 2 := by rw [hm1] at h1; norm_num at h1; linarith
      have hm0_gt : (0 : ℤ) < m 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (m 0 : ℝ))
      have hm0_lt : m 0 < 2 := by exact_mod_cast (by linarith : (m 0 : ℝ) < (2 : ℝ))
      have hm0 : m 0 = 1 := by omega
      ext i; fin_cases i <;> simp [hm0, hm1]
  · rintro (rfl | rfl)
    · refine ⟨fun _ ↦ 0, fun j ↦ by simp [indexTwoCone2], ?_⟩
      ext i; fin_cases i <;> simp [indexTwoCone2]
    · refine ⟨![1 / 2, 1 / 2], fun j ↦ ?_, ?_⟩
      · fin_cases j <;> norm_num [indexTwoCone2]
      · ext i; fin_cases i <;> norm_num [indexTwoCone2, Fin.sum_univ_two]

/-- Witness 3: a shifted-apex half-open 2D cone with apex `(1/2, 0)`, standard basis generators
`(1, 0)` and `(0, 1)`, ray `0` open (`isOpen 0 = true`), and ray `1` closed (`isOpen 1 = false`). -/
noncomputable def shiftedHalfOpenCone2 : HalfOpenSimplicialCone 2 2 where
  apex := ![1 / 2, 0]
  gens := fun j i ↦ if j = i then 1 else 0
  isOpen := ![true, false]
  linIndep := linearIndependent_of_det_ne_zero (fun j i ↦ if j = i then 1 else 0) (by
    rw [Matrix.det_fin_two]; norm_num)

/-- The shifted-apex half-open 2D cone has nontrivial apex `(1/2, 0) ≠ 0` and open ray `0`. -/
theorem shiftedHalfOpenCone2_apex_ne_zero : shiftedHalfOpenCone2.apex ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [shiftedHalfOpenCone2] at this

/-- The fundamental parallelepiped of `shiftedHalfOpenCone2` has the single lattice point `(1, 0)`.
-/
theorem parLatticePoints_shiftedHalfOpenCone2 :
    shiftedHalfOpenCone2.parLatticePoints = {![1, 0]} := by
  ext m
  simp only [mem_parLatticePoints_iff, mem_fundamentalParallelepiped_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, hm⟩
    have h0 : (m 0 : ℝ) = 1 / 2 + lam 0 := by
      have := congrFun hm 0
      simpa [shiftedHalfOpenCone2, Fin.sum_univ_two] using this
    have h1 : (m 1 : ℝ) = lam 1 := by
      have := congrFun hm 1
      simpa [shiftedHalfOpenCone2, Fin.sum_univ_two] using this
    have hl0 : 0 < lam 0 ∧ lam 0 ≤ 1 := by simpa [shiftedHalfOpenCone2] using hlam 0
    have hl1 : 0 ≤ lam 1 ∧ lam 1 < 1 := by simpa [shiftedHalfOpenCone2] using hlam 1
    have hm0_gt : (0 : ℤ) < m 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (m 0 : ℝ))
    have hm0_lt : m 0 < 2 := by exact_mod_cast (by linarith : (m 0 : ℝ) < (2 : ℝ))
    have hm1_ge : (0 : ℤ) ≤ m 1 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (m 1 : ℝ))
    have hm1_lt : m 1 < 1 := by exact_mod_cast (by linarith : (m 1 : ℝ) < (1 : ℝ))
    have hm0 : m 0 = 1 := by omega
    have hm1 : m 1 = 0 := by omega
    ext i; fin_cases i <;> simp [hm0, hm1]
  · rintro rfl
    refine ⟨![1 / 2, 0], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [shiftedHalfOpenCone2]
    · ext i; fin_cases i <;> norm_num [shiftedHalfOpenCone2, Fin.sum_univ_two]

end Convex.HalfOpenSimplicialCone
