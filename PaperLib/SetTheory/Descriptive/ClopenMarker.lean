module

public import PaperLib.SetTheory.Descriptive.BernoulliFreePart

/-!
# Clopen Marker Sets and Separated Partitions of the Bernoulli Shift

This module formalizes clopen marker sets and clopen orbit-separated finite partitions on the free
part $F(A^{\mathbb{Z}^n})$ of the $\mathbb{Z}^n$-Bernoulli shift. Given an orbit-separation radius
$d \ge 1$, a *clopen $d$-marker* is a clopen subset $M \subseteq F(A^{\mathbb{Z}^n})$ whose distinct
same-orbit elements lie at $\ell^\infty$ orbit distance at least $d$, and such that every point of
$F(A^{\mathbb{Z}^n})$ lies within strict $\ell^\infty$ orbit distance less than $d$ of $M$.

We first develop the general predicates `Descriptive.IsOrbitSeparated`,
`Descriptive.IsOrbitCovering`, and `Descriptive.IsClopenOrbitMarker`, prove that every open
$d$-separated $d$-covering set is automatically closed, and formalize the stage-by-stage greedy
construction from any countable clopen $d$-separated cover. Specializing to the binary alphabet
`Bool`, we construct a countable cover by separating cylinder sets to obtain the basic clopen
marker theorem on $F(2^{\mathbb{Z}^n})$, deduce clopen $R$-separated finite partitions of arbitrary
clopen subsets $X \subseteq F(2^{\mathbb{Z}^n})$, and establish concrete non-vacuity and sharpness
witnesses.

## Main declarations

- `Descriptive.IsOrbitSeparated`, `Descriptive.IsOrbitCovering`,
  `Descriptive.IsClopenOrbitMarker`: orbit separation, orbit covering, and clopen marker predicates
  on $F(A^{\mathbb{Z}^n})$, together with shift-action characterizations, monotonicity, and
  shift-invariance lemmas.
- `Descriptive.isClosed_of_isOpen_isOrbitSeparated_isOrbitCovering`: any open $d$-separated
  $d$-covering subset of $F(A^{\mathbb{Z}^n})$ is automatically closed.
- `Descriptive.clopenMarkerStage`, `Descriptive.clopenMarkerLimit`,
  `Descriptive.isClopenOrbitMarker_clopenMarkerLimit`: stage-by-stage construction of a clopen
  $d$-marker from a countable clopen $d$-separated cover of $F(A^{\mathbb{Z}^n})$.
- `Descriptive.exists_clopen_separated_cover_bool_intVec`,
  `Descriptive.exists_isClopenOrbitMarker_bool_intVec`,
  `Descriptive.exists_clopen_marker_bool_intVec`: existence of countable clopen $d$-separated
  covers and clopen $d$-markers on $F(2^{\mathbb{Z}^n})$ for every $n \in \mathbb{N}$ and $d \ge 1$.
- `Descriptive.exists_clopen_partition_of_isClopenOrbitMarker`,
  `Descriptive.exists_clopen_partition_orbitDist_ge`: clopen $R$-separated finite partitions of
  clopen subsets $X \subseteq F(2^{\mathbb{Z}^n})$.
- `Descriptive.nonempty_and_compl_nonempty_of_isClopenOrbitMarker`,
  `Descriptive.exists_clopen_marker_bool_intVec_two_two`,
  `Descriptive.exists_clopen_partition_orbitDist_ge_univ_two_six`,
  `Descriptive.not_isOrbitCovering_zero_bool_intVec`: non-vacuity and sharpness witnesses.

## References

* Su Gao, Tianhao Wang, *Strong marker sets and applications*, arXiv:2502.00598 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

open Set

section OrbitMarkerPredicates

variable {A : Type*} {n : ℕ}

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is *$d$-orbit-separated* if any two distinct
same-orbit points of $M$ have $\ell^\infty$ orbit distance at least $d$. -/
def IsOrbitSeparated (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℕ∞) ≤ orbitDist x y

/-- Definitional expansion of `Descriptive.IsOrbitSeparated`. -/
lemma isOrbitSeparated_def (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) :
    IsOrbitSeparated d M =
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℕ∞) ≤ orbitDist x y) := rfl

/-- Characterization of `Descriptive.IsOrbitSeparated` via `Descriptive.orbitDist`. -/
lemma isOrbitSeparated_iff {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))} :
    IsOrbitSeparated d M ↔
      ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℕ∞) ≤ orbitDist x y := Iff.rfl

/-- Shift-action characterization of `Descriptive.IsOrbitSeparated`: no point of $M$ can be shifted
back into $M$ by a nonzero vector $g \in \mathbb{Z}^n$ with $\|g\|_\infty < d$. -/
theorem isOrbitSeparated_iff_forall_freeShift {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))} :
    IsOrbitSeparated d M ↔
      ∀ x ∈ M, ∀ g : Fin n → ℤ, g ≠ 0 → intVecSupNorm g < d → freeShift g x ∉ M := by
  refine ⟨fun h x hx g hg0 hgd hgx ↦ ?_, fun h x hx y hy hxy horb ↦ ?_⟩
  · have hne : x ≠ freeShift g x := fun heq ↦ hg0 (eq_zero_of_freeShift_eq heq.symm)
    have hle : (d : ℕ∞) ≤ orbitDist x (freeShift g x) := h x hx (freeShift g x) hgx hne ⟨g, rfl⟩
    rw [orbitDist_freeShift_eq, Nat.cast_le] at hle
    exact (not_le_of_gt hgd) hle
  · rcases horb with ⟨g, rfl⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hxy (freeShift_zero x).symm
    have hge : d ≤ intVecSupNorm g := by
      by_contra hlt
      exact h x hx g hg0 (Nat.lt_of_not_ge hlt) hy
    rw [orbitDist_freeShift_eq, Nat.cast_le]
    exact hge

/-- Every subset of a $d$-orbit-separated set is $d$-orbit-separated. -/
lemma IsOrbitSeparated.subset {d : ℕ} {M N : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitSeparated d M) (hNM : N ⊆ M) : IsOrbitSeparated d N :=
  fun x hx y hy hxy horb ↦ hM x (hNM hx) y (hNM hy) hxy horb

/-- Monotonicity of `Descriptive.IsOrbitSeparated` in the separation radius. -/
lemma IsOrbitSeparated.of_le {d₁ d₂ : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitSeparated d₂ M) (hd : d₁ ≤ d₂) : IsOrbitSeparated d₁ M :=
  fun x hx y hy hxy horb ↦ (Nat.cast_le.mpr hd).trans (hM x hx y hy hxy horb)

/-- The empty set is $d$-orbit-separated for every radius $d$. -/
@[simp] lemma isOrbitSeparated_empty (d : ℕ) :
    IsOrbitSeparated d (∅ : Set (addFreePart A (Fin n → ℤ))) :=
  fun _ hx ↦ hx.elim

/-- Shifting a $d$-orbit-separated set by $g \in \mathbb{Z}^n$ preserves $d$-orbit-separation. -/
lemma IsOrbitSeparated.image_freeShift {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitSeparated d M) (g : Fin n → ℤ) :
    IsOrbitSeparated d (freeShift g '' M) := by
  rw [isOrbitSeparated_iff_forall_freeShift] at hM ⊢
  rintro _ ⟨x, hx, rfl⟩ s hs0 hsd ⟨y, hy, hyeq⟩
  have hxy : freeShift s x = y := by
    apply freeShift_injective g
    rw [freeShift_comm, hyeq]
  exact hM x hx s hs0 hsd (hxy.symm ▸ hy)

/-- Taking the preimage of a $d$-orbit-separated set under `Descriptive.freeShift g` preserves
$d$-orbit-separation. -/
lemma IsOrbitSeparated.preimage_freeShift {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitSeparated d M) (g : Fin n → ℤ) :
    IsOrbitSeparated d (freeShift g ⁻¹' M) := by
  rw [isOrbitSeparated_iff_forall_freeShift] at hM ⊢
  intro x hx s hs0 hsd hsx
  have hcomm : freeShift s (freeShift g x) = freeShift g (freeShift s x) := freeShift_comm s g x
  exact hM (freeShift g x) hx s hs0 hsd (hcomm.symm ▸ hsx)

/-- Image under `Descriptive.freeShift g` preserves and reflects `Descriptive.IsOrbitSeparated`. -/
@[simp, grind =] lemma isOrbitSeparated_image_freeShift_iff {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (g : Fin n → ℤ) :
    IsOrbitSeparated d (freeShift g '' M) ↔ IsOrbitSeparated d M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_freeShift g⟩
  have h' := h.image_freeShift (-g)
  have heq : freeShift (-g) '' (freeShift g '' M) = M := by
    ext x
    simp only [mem_image]
    refine ⟨?_, fun hx ↦ ⟨freeShift g x, ⟨x, hx, rfl⟩, freeShift_neg_add g x⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  rwa [heq] at h'

/-- Preimage under `Descriptive.freeShift g` preserves and reflects
`Descriptive.IsOrbitSeparated`. -/
@[simp, grind =] lemma isOrbitSeparated_preimage_freeShift_iff {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (g : Fin n → ℤ) :
    IsOrbitSeparated d (freeShift g ⁻¹' M) ↔ IsOrbitSeparated d M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_freeShift g⟩
  have h' := h.preimage_freeShift (-g)
  have heq : freeShift (-g) ⁻¹' (freeShift g ⁻¹' M) = M := by
    ext x
    simp
  rwa [heq] at h'

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is *$d$-orbit-covering* if every point of
$F(A^{\mathbb{Z}^n})$ lies within strict $\ell^\infty$ orbit distance less than $d$ of some point
of $M$. -/
def IsOrbitCovering (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  ∀ x : addFreePart A (Fin n → ℤ), ∃ y ∈ M, orbitDist x y < (d : ℕ∞)

/-- Definitional expansion of `Descriptive.IsOrbitCovering`. -/
lemma isOrbitCovering_def (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) :
    IsOrbitCovering d M =
      (∀ x : addFreePart A (Fin n → ℤ), ∃ y ∈ M, orbitDist x y < (d : ℕ∞)) := rfl

/-- Characterization of `Descriptive.IsOrbitCovering` via `Descriptive.orbitDist`. -/
lemma isOrbitCovering_iff {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))} :
    IsOrbitCovering d M ↔
      ∀ x : addFreePart A (Fin n → ℤ), ∃ y ∈ M, orbitDist x y < (d : ℕ∞) := Iff.rfl

/-- Shift-action characterization of `Descriptive.IsOrbitCovering`: every point can be shifted into
$M$ by some vector $g \in \mathbb{Z}^n$ with $\|g\|_\infty < d$. -/
theorem isOrbitCovering_iff_forall_exists_freeShift {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} :
    IsOrbitCovering d M ↔
      ∀ x : addFreePart A (Fin n → ℤ),
        ∃ g : Fin n → ℤ, intVecSupNorm g < d ∧ freeShift g x ∈ M := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rcases h x with ⟨y, hyM, hlt⟩
    rcases orbitDist_lt_iff.mp hlt with ⟨g, rfl, hgd⟩
    exact ⟨g, hgd, hyM⟩
  · rcases h x with ⟨g, hgd, hgx⟩
    exact ⟨freeShift g x, hgx, orbitDist_lt_iff.mpr ⟨g, rfl, hgd⟩⟩

/-- Every superset of a $d$-orbit-covering set is $d$-orbit-covering. -/
lemma IsOrbitCovering.mono {d : ℕ} {M N : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitCovering d M) (hMN : M ⊆ N) : IsOrbitCovering d N :=
  fun x ↦ let ⟨y, hyM, hlt⟩ := hM x; ⟨y, hMN hyM, hlt⟩

/-- Monotonicity of `Descriptive.IsOrbitCovering` in the covering radius. -/
lemma IsOrbitCovering.of_le {d₁ d₂ : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsOrbitCovering d₁ M) (hd : d₁ ≤ d₂) : IsOrbitCovering d₂ M :=
  fun x ↦ let ⟨y, hyM, hlt⟩ := hM x; ⟨y, hyM, hlt.trans_le (Nat.cast_le.mpr hd)⟩

/-- Image under `Descriptive.freeShift g` preserves and reflects `Descriptive.IsOrbitCovering`. -/
@[simp, grind =] lemma isOrbitCovering_image_freeShift_iff {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (g : Fin n → ℤ) :
    IsOrbitCovering d (freeShift g '' M) ↔ IsOrbitCovering d M := by
  rw [isOrbitCovering_iff_forall_exists_freeShift, isOrbitCovering_iff_forall_exists_freeShift]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rcases h (freeShift g x) with ⟨s, hsd, y, hyM, hyeq⟩
    refine ⟨s, hsd, ?_⟩
    have hxy : freeShift s x = y := by
      apply freeShift_injective g
      rw [hyeq, freeShift_comm]
    exact hxy.symm ▸ hyM
  · rcases h (freeShift (-g) x) with ⟨s, hsd, hsx⟩
    refine ⟨s, hsd, freeShift s (freeShift (-g) x), hsx, ?_⟩
    rw [freeShift_comm, freeShift_add_neg]

/-- Preimage under `Descriptive.freeShift g` preserves and reflects
`Descriptive.IsOrbitCovering`. -/
@[simp, grind =] lemma isOrbitCovering_preimage_freeShift_iff {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (g : Fin n → ℤ) :
    IsOrbitCovering d (freeShift g ⁻¹' M) ↔ IsOrbitCovering d M := by
  have heq : freeShift g ⁻¹' M = freeShift (-g) '' M := by
    ext x
    simp only [mem_preimage, mem_image]
    refine ⟨fun hx ↦ ⟨freeShift g x, hx, freeShift_neg_add g x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa using hy
  rw [heq, isOrbitCovering_image_freeShift_iff]

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is a *clopen $d$-marker* if it is clopen,
$d$-orbit-separated, and $d$-orbit-covering. -/
def IsClopenOrbitMarker [TopologicalSpace A] (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  IsClopen M ∧ IsOrbitSeparated d M ∧ IsOrbitCovering d M

/-- Definitional expansion of `Descriptive.IsClopenOrbitMarker`. -/
lemma isClopenOrbitMarker_def [TopologicalSpace A] (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) :
    IsClopenOrbitMarker d M =
      (IsClopen M ∧ IsOrbitSeparated d M ∧ IsOrbitCovering d M) := rfl

/-- Characterization of `Descriptive.IsClopenOrbitMarker`. -/
@[simp, grind =] lemma isClopenOrbitMarker_iff [TopologicalSpace A] {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} :
    IsClopenOrbitMarker d M ↔
      IsClopen M ∧ IsOrbitSeparated d M ∧ IsOrbitCovering d M := Iff.rfl

/-- Every open $d$-orbit-separated and $d$-orbit-covering subset of $F(A^{\mathbb{Z}^n})$ is
automatically closed. -/
theorem isClosed_of_isOpen_isOrbitSeparated_isOrbitCovering [TopologicalSpace A] {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hopen : IsOpen M) (hsep : IsOrbitSeparated d M)
    (hcov : IsOrbitCovering d M) : IsClosed M := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hxM
  rcases isOrbitCovering_iff_forall_exists_freeShift.mp hcov x with ⟨g, hgd, hgxM⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hxM (by simpa using hgxM)
  refine ⟨freeShift g ⁻¹' M, ?_, hopen.preimage (continuous_freeShift g), hgxM⟩
  intro y hy hyM
  exact isOrbitSeparated_iff_forall_freeShift.mp hsep y hyM g hg0 hgd hy

/-- An open $d$-orbit-separated and $d$-orbit-covering subset of $F(A^{\mathbb{Z}^n})$ is a clopen
$d$-marker. -/
theorem isClopenOrbitMarker_of_isOpen [TopologicalSpace A] {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hopen : IsOpen M) (hsep : IsOrbitSeparated d M)
    (hcov : IsOrbitCovering d M) : IsClopenOrbitMarker d M :=
  ⟨⟨isClosed_of_isOpen_isOrbitSeparated_isOrbitCovering hopen hsep hcov, hopen⟩, hsep, hcov⟩

end OrbitMarkerPredicates

section ClopenMarkerConstruction

variable {A : Type*} {n : ℕ}

/-- Stage $k$ of the greedy clopen marker construction on $F(A^{\mathbb{Z}^n})$ associated to a
countable family `U` and separation radius $d$: starting from $\emptyset$, stage $k + 1$ adjoins
all points of `U k` having no nonzero shift of $\ell^\infty$ norm at most $d - 1$ inside stage
$k$. -/
def clopenMarkerStage (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d : ℕ) :
    ℕ → Set (addFreePart A (Fin n → ℤ))
  | 0 => ∅
  | k + 1 =>
      clopenMarkerStage U d k ∪
        (U k \ ⋃ g ∈ (supBallFinset n (d - 1)).erase 0,
          freeShift g ⁻¹' clopenMarkerStage U d k)

/-- Stage $0$ of `Descriptive.clopenMarkerStage` is empty. -/
@[simp, grind =] lemma clopenMarkerStage_zero (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d : ℕ) :
    clopenMarkerStage U d 0 = ∅ := rfl

/-- Recursive step of `Descriptive.clopenMarkerStage`. -/
lemma clopenMarkerStage_succ (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d k : ℕ) :
    clopenMarkerStage U d (k + 1) =
      clopenMarkerStage U d k ∪
        (U k \ ⋃ g ∈ (supBallFinset n (d - 1)).erase 0,
          freeShift g ⁻¹' clopenMarkerStage U d k) := rfl

/-- The stages of `Descriptive.clopenMarkerStage` are monotonically increasing. -/
lemma clopenMarkerStage_mono (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d : ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    clopenMarkerStage U d i ⊆ clopenMarkerStage U d j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

/-- The limit marker set $\bigcup_{k \in \mathbb{N}} M_k$ obtained from
`Descriptive.clopenMarkerStage`. -/
def clopenMarkerLimit (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d : ℕ) :
    Set (addFreePart A (Fin n → ℤ)) :=
  ⋃ k : ℕ, clopenMarkerStage U d k

/-- Definitional expansion of `Descriptive.clopenMarkerLimit`. -/
lemma clopenMarkerLimit_def (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d : ℕ) :
    clopenMarkerLimit U d = ⋃ k : ℕ, clopenMarkerStage U d k := rfl

/-- Every finite stage is contained in `Descriptive.clopenMarkerLimit`. -/
lemma clopenMarkerStage_subset_limit (U : ℕ → Set (addFreePart A (Fin n → ℤ))) (d k : ℕ) :
    clopenMarkerStage U d k ⊆ clopenMarkerLimit U d :=
  subset_iUnion (clopenMarkerStage U d) k

/-- Every stage `Descriptive.clopenMarkerStage U d k` is clopen whenever each `U j` is clopen. -/
theorem isClopen_clopenMarkerStage [TopologicalSpace A]
    {U : ℕ → Set (addFreePart A (Fin n → ℤ))} (hU : ∀ k, IsClopen (U k)) (d k : ℕ) :
    IsClopen (clopenMarkerStage U d k) := by
  induction k with
  | zero => exact isClopen_empty
  | succ k ih =>
    rw [clopenMarkerStage_succ]
    refine ih.union ((hU k).diff ?_)
    have hfin : ((supBallFinset n (d - 1)).erase 0 : Set (Fin n → ℤ)).Finite :=
      Finset.finite_toSet _
    exact hfin.isClopen_biUnion fun g _ ↦ ih.preimage (continuous_freeShift g)

/-- Every stage `Descriptive.clopenMarkerStage U d k` is $d$-orbit-separated whenever $d \ge 1$ and
each `U j` is $d$-orbit-separated. -/
theorem isOrbitSeparated_clopenMarkerStage {U : ℕ → Set (addFreePart A (Fin n → ℤ))}
    {d : ℕ} (hd : 1 ≤ d) (hsep : ∀ k, IsOrbitSeparated d (U k)) (k : ℕ) :
    IsOrbitSeparated d (clopenMarkerStage U d k) := by
  induction k with
  | zero => exact isOrbitSeparated_empty d
  | succ k ih =>
    rw [isOrbitSeparated_iff_forall_freeShift]
    intro x hx g hg0 hgd hgx
    have hg_mem : g ∈ (supBallFinset n (d - 1)).erase 0 := by
      rw [Finset.mem_erase, mem_supBallFinset_iff]
      exact ⟨hg0, by omega⟩
    have hng_mem : -g ∈ (supBallFinset n (d - 1)).erase 0 := by
      rw [Finset.mem_erase, mem_supBallFinset_iff, intVecSupNorm_neg]
      exact ⟨neg_ne_zero.mpr hg0, by omega⟩
    rw [clopenMarkerStage_succ] at hx hgx
    rcases hx with hx_prev | ⟨hxU, hx_excl⟩
    · rcases hgx with hgx_prev | ⟨_, hgx_excl⟩
      · exact isOrbitSeparated_iff_forall_freeShift.mp ih x hx_prev g hg0 hgd hgx_prev
      · apply hgx_excl
        refine mem_biUnion hng_mem ?_
        simpa using hx_prev
    · rcases hgx with hgx_prev | ⟨hgxU, _⟩
      · apply hx_excl
        exact mem_biUnion hg_mem hgx_prev
      · exact isOrbitSeparated_iff_forall_freeShift.mp (hsep k) x hxU g hg0 hgd hgxU

/-- The limit set `Descriptive.clopenMarkerLimit U d` is $d$-orbit-separated whenever $d \ge 1$ and
each `U k` is $d$-orbit-separated. -/
theorem isOrbitSeparated_clopenMarkerLimit {U : ℕ → Set (addFreePart A (Fin n → ℤ))}
    {d : ℕ} (hd : 1 ≤ d) (hsep : ∀ k, IsOrbitSeparated d (U k)) :
    IsOrbitSeparated d (clopenMarkerLimit U d) := by
  rw [isOrbitSeparated_iff_forall_freeShift]
  intro x hx g hg0 hgd hgx
  rcases mem_iUnion.mp hx with ⟨k₁, hk₁⟩
  rcases mem_iUnion.mp hgx with ⟨k₂, hk₂⟩
  let k := max k₁ k₂
  have hx' : x ∈ clopenMarkerStage U d k := clopenMarkerStage_mono U d (le_max_left k₁ k₂) hk₁
  have hgx' : freeShift g x ∈ clopenMarkerStage U d k :=
    clopenMarkerStage_mono U d (le_max_right k₁ k₂) hk₂
  exact isOrbitSeparated_iff_forall_freeShift.mp
    (isOrbitSeparated_clopenMarkerStage hd hsep k) x hx' g hg0 hgd hgx'

/-- The limit set `Descriptive.clopenMarkerLimit U d` is $d$-orbit-covering whenever $d \ge 1$ and
`U` covers $F(A^{\mathbb{Z}^n})$. -/
theorem isOrbitCovering_clopenMarkerLimit {U : ℕ → Set (addFreePart A (Fin n → ℤ))}
    {d : ℕ} (hd : 1 ≤ d) (hcov : (⋃ k, U k) = Set.univ) :
    IsOrbitCovering d (clopenMarkerLimit U d) := by
  rw [isOrbitCovering_iff_forall_exists_freeShift]
  intro x
  have hxuniv : x ∈ ⋃ k, U k := hcov.symm ▸ mem_univ x
  rcases mem_iUnion.mp hxuniv with ⟨k, hxUk⟩
  by_cases hex : ∃ g ∈ (supBallFinset n (d - 1)).erase 0, freeShift g x ∈ clopenMarkerStage U d k
  · rcases hex with ⟨g, hgmem, hgx⟩
    have hgle : intVecSupNorm g ≤ d - 1 := mem_supBallFinset_iff.mp (Finset.mem_of_mem_erase hgmem)
    exact ⟨g, by omega, clopenMarkerStage_subset_limit U d k hgx⟩
  · refine ⟨0, by rw [intVecSupNorm_zero]; omega, ?_⟩
    rw [freeShift_zero]
    refine clopenMarkerStage_subset_limit U d (k + 1) ?_
    rw [clopenMarkerStage_succ]
    refine Or.inr ⟨hxUk, fun hmem ↦ ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨g, hgmem, hgx⟩
    exact hex ⟨g, hgmem, hgx⟩

/-- If `U` is a countable clopen $d$-orbit-separated cover of $F(A^{\mathbb{Z}^n})$ with $d \ge 1$,
then `Descriptive.clopenMarkerLimit U d` is a clopen $d$-marker. -/
theorem isClopenOrbitMarker_clopenMarkerLimit [TopologicalSpace A]
    {U : ℕ → Set (addFreePart A (Fin n → ℤ))} {d : ℕ} (hd : 1 ≤ d)
    (hclop : ∀ k, IsClopen (U k)) (hcov : (⋃ k, U k) = Set.univ)
    (hsep : ∀ k, IsOrbitSeparated d (U k)) :
    IsClopenOrbitMarker d (clopenMarkerLimit U d) := by
  have hopen : IsOpen (clopenMarkerLimit U d) :=
    isOpen_iUnion fun k ↦ (isClopen_clopenMarkerStage hclop d k).isOpen
  exact isClopenOrbitMarker_of_isOpen hopen
    (isOrbitSeparated_clopenMarkerLimit hd hsep)
    (isOrbitCovering_clopenMarkerLimit hd hcov)

end ClopenMarkerConstruction

section BasicClopenMarker

private def extendBoolPattern {n : ℕ} (S : Finset (Fin n → ℤ)) (p : S → Bool) :
    (Fin n → ℤ) → Bool :=
  fun v ↦ if hv : v ∈ S then p ⟨v, hv⟩ else false

private lemma extendBoolPattern_of_mem {n : ℕ} {S : Finset (Fin n → ℤ)} (p : S → Bool)
    {v : Fin n → ℤ} (hv : v ∈ S) :
    extendBoolPattern S p v = p ⟨v, hv⟩ := by
  simp [extendBoolPattern, hv]

private def IsSeparatingBoolPattern (n d N : ℕ)
    (p : supBallFinset n (N + (d - 1)) → Bool) : Prop :=
  ∀ g ∈ supBallFinset n (d - 1), g ≠ 0 →
    ∃ h ∈ supBallFinset n N,
      extendBoolPattern (supBallFinset n (N + (d - 1))) p (g + h) ≠
        extendBoolPattern (supBallFinset n (N + (d - 1))) p h

private lemma isOrbitSeparated_freeCylinder_of_isSeparatingBoolPattern {n d N : ℕ} (hd : 1 ≤ d)
    {p : supBallFinset n (N + (d - 1)) → Bool} (hp : IsSeparatingBoolPattern n d N p) :
    IsOrbitSeparated d
      (freeCylinder (supBallFinset n (N + (d - 1)))
        (extendBoolPattern (supBallFinset n (N + (d - 1))) p)) := by
  rw [isOrbitSeparated_iff_forall_freeShift]
  intro x hx g hg0 hgd hgx
  have hgB : g ∈ supBallFinset n (d - 1) := mem_supBallFinset_iff.mpr (by omega)
  rcases hp g hgB hg0 with ⟨h, hhN, hdiff⟩
  have hh_norm : intVecSupNorm h ≤ N := mem_supBallFinset_iff.mp hhN
  have hh_dom : h ∈ supBallFinset n (N + (d - 1)) := mem_supBallFinset_iff.mpr (by omega)
  have hgh_dom : g + h ∈ supBallFinset n (N + (d - 1)) := by
    rw [mem_supBallFinset_iff]
    exact (intVecSupNorm_add_le g h).trans (by omega)
  have hx_gh : x.val (g + h) = extendBoolPattern (supBallFinset n (N + (d - 1))) p (g + h) :=
    hx (g + h) hgh_dom
  have hgx_h : (freeShift g x).val h = extendBoolPattern (supBallFinset n (N + (d - 1))) p h :=
    hgx h hh_dom
  have heq : x.val (g + h) = (freeShift g x).val h := rfl
  exact hdiff (hx_gh.symm.trans (heq.trans hgx_h))

private lemma exists_separatingBoolPattern_mem {n d : ℕ}
    (x : addFreePart Bool (Fin n → ℤ)) :
    ∃ N : ℕ, ∃ p : supBallFinset n (N + (d - 1)) → Bool,
      IsSeparatingBoolPattern n d N p ∧
        x ∈ freeCylinder (supBallFinset n (N + (d - 1)))
          (extendBoolPattern (supBallFinset n (N + (d - 1))) p) := by
  classical
  have hw_ex : ∀ g : Fin n → ℤ, g ≠ 0 → ∃ h : Fin n → ℤ, x.val (g + h) ≠ x.val h := by
    intro g hg0
    have hne : SymbolicDynamics.FullShift.shift g x.val ≠ x.val := x.property g hg0
    exact Function.ne_iff.mp hne
  let w : (Fin n → ℤ) → (Fin n → ℤ) := fun g ↦
    if hg : g ≠ 0 then Classical.choose (hw_ex g hg) else 0
  let N : ℕ := ((supBallFinset n (d - 1)).erase 0).sup fun g ↦ intVecSupNorm (w g)
  let p : supBallFinset n (N + (d - 1)) → Bool := fun v ↦ x.val v.val
  refine ⟨N, p, ?_, ?_⟩
  · intro g hgB hg0
    have hgE : g ∈ (supBallFinset n (d - 1)).erase 0 := Finset.mem_erase.mpr ⟨hg0, hgB⟩
    have hwg_norm : intVecSupNorm (w g) ≤ N :=
      Finset.le_sup (f := fun v ↦ intVecSupNorm (w v)) hgE
    have hwg_mem : w g ∈ supBallFinset n N := mem_supBallFinset_iff.mpr hwg_norm
    have hwg_dom : w g ∈ supBallFinset n (N + (d - 1)) := mem_supBallFinset_iff.mpr (by omega)
    have hgw_dom : g + w g ∈ supBallFinset n (N + (d - 1)) := by
      rw [mem_supBallFinset_iff]
      have hg_norm : intVecSupNorm g ≤ d - 1 := mem_supBallFinset_iff.mp hgB
      exact (intVecSupNorm_add_le g (w g)).trans (by omega)
    refine ⟨w g, hwg_mem, ?_⟩
    rw [extendBoolPattern_of_mem p hgw_dom, extendBoolPattern_of_mem p hwg_dom]
    have hspec : x.val (g + w g) ≠ x.val (w g) := by
      simpa [w, hg0] using Classical.choose_spec (hw_ex g hg0)
    exact hspec
  · intro v hv
    rw [extendBoolPattern_of_mem p hv]

/-- For every $n \in \mathbb{N}$ and $d \ge 1$, the free part $F(2^{\mathbb{Z}^n})$ admits a
countable cover by clopen $d$-orbit-separated sets. -/
theorem exists_clopen_separated_cover_bool_intVec (n d : ℕ) (hd : 1 ≤ d) :
    ∃ U : ℕ → Set (addFreePart Bool (Fin n → ℤ)),
      (∀ k, IsClopen (U k)) ∧ (⋃ k, U k) = Set.univ ∧ ∀ k, IsOrbitSeparated d (U k) := by
  classical
  let Idx := Σ N : ℕ, {p : supBallFinset n (N + (d - 1)) → Bool // IsSeparatingBoolPattern n d N p}
  let cyl : Idx → Set (addFreePart Bool (Fin n → ℤ)) := fun idx ↦
    freeCylinder (supBallFinset n (idx.1 + (d - 1)))
      (extendBoolPattern (supBallFinset n (idx.1 + (d - 1))) idx.2.val)
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat Idx
  let U : ℕ → Set (addFreePart Bool (Fin n → ℤ)) := fun k ↦
    if hk : ∃ idx : Idx, e idx = k then cyl (Classical.choose hk) else ∅
  refine ⟨U, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : ∃ idx : Idx, e idx = k
    · simp only [U, dite_eq_left hk]
      exact isClopen_freeCylinder _ _
    · simp only [U, dite_eq_right hk]
      exact isClopen_empty
  · refine eq_univ_of_forall fun x ↦ ?_
    rcases exists_separatingBoolPattern_mem (d := d) x with ⟨N, p, hp, hx⟩
    let idx : Idx := ⟨N, ⟨p, hp⟩⟩
    have hex : ∃ idx' : Idx, e idx' = e idx := ⟨idx, rfl⟩
    have hchoose : Classical.choose hex = idx := he_inj (Classical.choose_spec hex)
    refine mem_iUnion.mpr ⟨e idx, ?_⟩
    simp only [U, dite_eq_left hex, hchoose]
    exact hx
  · intro k
    by_cases hk : ∃ idx : Idx, e idx = k
    · simp only [U, dite_eq_left hk]
      exact isOrbitSeparated_freeCylinder_of_isSeparatingBoolPattern hd
          (Classical.choose hk).2.property
    · simp only [U, dite_eq_right hk]
      exact isOrbitSeparated_empty d

/-- Basic clopen marker theorem (bundled form): for every $n \in \mathbb{N}$ and $d \ge 1$, the
free part $F(2^{\mathbb{Z}^n})$ admits a clopen $d$-marker. -/
theorem exists_isClopenOrbitMarker_bool_intVec (n d : ℕ) (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopenOrbitMarker d M := by
  rcases exists_clopen_separated_cover_bool_intVec n d hd with ⟨U, hclop, hcov, hsep⟩
  exact ⟨clopenMarkerLimit U d, isClopenOrbitMarker_clopenMarkerLimit hd hclop hcov hsep⟩

/-- Basic clopen marker theorem: for every $n \in \mathbb{N}$ and $d \ge 1$, there exists a clopen
set $M \subseteq F(2^{\mathbb{Z}^n})$ such that distinct same-orbit points of $M$ have $\ell^\infty$
orbit distance at least $d$, and every point of $F(2^{\mathbb{Z}^n})$ lies at strict $\ell^\infty$
orbit distance less than $d$ from $M$. -/
theorem exists_clopen_marker_bool_intVec (n d : ℕ) (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℕ∞) ≤ orbitDist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∃ y ∈ M, orbitDist x y < d) := by
  rcases exists_isClopenOrbitMarker_bool_intVec n d hd with ⟨M, hclop, hsep, hcov⟩
  exact ⟨M, hclop, hsep, hcov⟩

end BasicClopenMarker

section ClopenSeparatedPartition

variable {A : Type*} {n : ℕ}

/-- Any clopen $d$-marker ($d \ge 1$) on $F(A^{\mathbb{Z}^n})$ induces a finite clopen
$d$-orbit-separated partition of every clopen subset $X \subseteq F(A^{\mathbb{Z}^n})$. -/
theorem exists_clopen_partition_of_isClopenOrbitMarker [TopologicalSpace A] {d : ℕ} (hd : 1 ≤ d)
    {M X : Set (addFreePart A (Fin n → ℤ))} (hM : IsClopenOrbitMarker d M) (hX : IsClopen X) :
    ∃ H : ℕ, ∃ P : Fin H → Set (addFreePart A (Fin n → ℤ)),
      (∀ h, IsClopen (P h)) ∧
      (∀ h, P h ⊆ X) ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (P h₁) (P h₂)) ∧
      (⋃ h : Fin H, P h) = X ∧
      ∀ h, IsOrbitSeparated d (P h) := by
  classical
  let B := supBallFinset n (d - 1)
  let e : Fin B.card ≃ {g : Fin n → ℤ // g ∈ B} := B.equivFin.symm
  let cover : Fin B.card → Set (addFreePart A (Fin n → ℤ)) := fun h ↦
    (freeShift (-(e h).val) ⁻¹' M) ∩ X
  let P : Fin B.card → Set (addFreePart A (Fin n → ℤ)) := fun h ↦
    cover h \ ⋃ j ∈ Finset.Iio h, cover j
  have hcover_clopen : ∀ h, IsClopen (cover h) := fun h ↦
    (hM.1.preimage (continuous_freeShift _)).inter hX
  refine ⟨B.card, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hfin : ((Finset.Iio h : Finset (Fin B.card)) : Set (Fin B.card)).Finite :=
      Finset.finite_toSet _
    exact (hcover_clopen h).diff (hfin.isClopen_biUnion fun j _ ↦ hcover_clopen j)
  · intro h x hx
    exact hx.1.2
  · intro h₁ h₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂.2 (mem_biUnion (Finset.mem_Iio.mpr hlt) hx₁.1)
    · exact hx₁.2 (mem_biUnion (Finset.mem_Iio.mpr hgt) hx₂.1)
  · refine Subset.antisymm (iUnion_subset fun h x hx ↦ hx.1.2) fun x hxX ↦ ?_
    rcases isOrbitCovering_iff_forall_exists_freeShift.mp hM.2.2 x with ⟨g, hgd, hgxM⟩
    have hngB : -g ∈ B := by
      rw [mem_supBallFinset_iff, intVecSupNorm_neg]
      omega
    let h₀ : Fin B.card := e.symm ⟨-g, hngB⟩
    have hx_h₀ : x ∈ cover h₀ := by
      refine ⟨?_, hxX⟩
      have heh₀ : (e h₀).val = -g := congr_arg Subtype.val (e.apply_symm_apply ⟨-g, hngB⟩)
      simpa [heh₀] using hgxM
    let S : Finset (Fin B.card) := Finset.univ.filter fun h ↦ x ∈ cover h
    have hS : S.Nonempty := ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_h₀⟩⟩
    let hmin := S.min' hS
    have hhmin_mem : x ∈ cover hmin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine mem_iUnion.mpr ⟨hmin, hhmin_mem, ?_⟩
    intro hprev
    rcases mem_iUnion₂.mp hprev with ⟨j, hjlt, hxj⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    have hle : hmin ≤ j := Finset.min'_le S j hjS
    exact not_lt_of_ge hle (Finset.mem_Iio.mp hjlt)
  · intro h
    have hsep_pre : IsOrbitSeparated d (freeShift (-(e h).val) ⁻¹' M) := hM.2.1.preimage_freeShift _
    exact hsep_pre.subset fun _ hx ↦ hx.1.1

/-- Clopen $R$-separated finite partition theorem: for every $n, R \in \mathbb{N}$ and every clopen
subset $X \subseteq F(2^{\mathbb{Z}^n})$, there exists a finite pairwise-disjoint clopen partition
$(P_h)_{h \in \mathrm{Fin}\,H}$ of $X$ whose parts each have pairwise $\ell^\infty$ orbit distance
at least $R$ between distinct same-orbit points. -/
theorem exists_clopen_partition_orbitDist_ge (n R : ℕ)
    {X : Set (addFreePart Bool (Fin n → ℤ))} (hX : IsClopen X) :
    ∃ H : ℕ, ∃ P : Fin H → Set (addFreePart Bool (Fin n → ℤ)),
      (∀ h, IsClopen (P h)) ∧
      (∀ h, P h ⊆ X) ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (P h₁) (P h₂)) ∧
      (⋃ h : Fin H, P h) = X ∧
      ∀ h, ∀ x ∈ P h, ∀ y ∈ P h, x ≠ y → SameOrbit x y → (R : ℕ∞) ≤ orbitDist x y := by
  let d : ℕ := max R 1
  have hd : 1 ≤ d := le_max_right R 1
  have hRd : R ≤ d := le_max_left R 1
  rcases exists_isClopenOrbitMarker_bool_intVec n d hd with ⟨M, hM⟩
  rcases exists_clopen_partition_of_isClopenOrbitMarker hd hM hX with
    ⟨H, P, hclop, hsub, hdisj, hunion, hsep⟩
  exact ⟨H, P, hclop, hsub, hdisj, hunion, fun h ↦ (hsep h).of_le hRd⟩

end ClopenSeparatedPartition

section Witnesses

/-- For $n \ge 1$ and $d \ge 2$, every clopen $d$-marker in $F(2^{\mathbb{Z}^n})$ is nonempty and
has nonempty complement. -/
theorem nonempty_and_compl_nonempty_of_isClopenOrbitMarker {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopenOrbitMarker d M) :
    M.Nonempty ∧ Mᶜ.Nonempty := by
  have : Nontrivial (addFreePart Bool (Fin n → ℤ)) := nontrivial_addFreePart_bool_intVec n
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin n → ℤ)))
  rcases hM.2.2 x₀ with ⟨y, hyM, _⟩
  let k₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℤ := Combinatorics.Grid.stdBasisVec n k₀
  have he₀_ne : e₀ ≠ 0 := Combinatorics.Grid.stdBasisVec_ne_zero k₀
  have he₀_norm : intVecSupNorm e₀ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [intVecSupNorm_le_iff]
      intro j
      by_cases hjk : j = k₀
      · subst hjk; simp [e₀]
      · simp [e₀, Combinatorics.Grid.stdBasisVec_ne hjk]
    · have hk := natAbs_le_intVecSupNorm e₀ k₀
      simpa [e₀] using hk
  have hnot : freeShift e₀ y ∉ M :=
    isOrbitSeparated_iff_forall_freeShift.mp hM.2.1 y hyM e₀ he₀_ne (by omega)
  exact ⟨⟨y, hyM⟩, ⟨freeShift e₀ y, hnot⟩⟩

/-- Concrete non-vacuity witness: on $F(2^{\mathbb{Z}^2})$, there exists a clopen $2$-marker $M$
that is both nonempty and co-nonempty. -/
theorem exists_clopen_marker_bool_intVec_two_two :
    ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)),
      IsClopenOrbitMarker 2 M ∧ M.Nonempty ∧ Mᶜ.Nonempty := by
  rcases exists_isClopenOrbitMarker_bool_intVec 2 2 (by decide) with ⟨M, hM⟩
  rcases nonempty_and_compl_nonempty_of_isClopenOrbitMarker (by decide) (by decide) hM with
    ⟨hne, hcne⟩
  exact ⟨M, hM, hne, hcne⟩

/-- Concrete non-vacuity witness: on $F(2^{\mathbb{Z}^2})$, `Set.univ` admits a finite clopen
$6$-orbit-separated partition with at least two distinct nonempty parts. -/
theorem exists_clopen_partition_orbitDist_ge_univ_two_six :
    ∃ H : ℕ, ∃ P : Fin H → Set (addFreePart Bool (Fin 2 → ℤ)),
      (∀ h, IsClopen (P h)) ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (P h₁) (P h₂)) ∧
      (⋃ h : Fin H, P h) = Set.univ ∧
      (∀ h, ∀ x ∈ P h, ∀ y ∈ P h, x ≠ y → SameOrbit x y → (6 : ℕ∞) ≤ orbitDist x y) ∧
      ∃ h₁ h₂ : Fin H, h₁ ≠ h₂ ∧ (P h₁).Nonempty ∧ (P h₂).Nonempty := by
  rcases exists_clopen_partition_orbitDist_ge 2 6 isClopen_univ with
    ⟨H, P, hclop, _, hdisj, hunion, hsep⟩
  rcases exists_stdSchreierGraph_adj_bool_intVec (n := 2) (by decide) with ⟨x, y, hadj⟩
  have hx_mem : x ∈ ⋃ h : Fin H, P h := hunion.symm ▸ mem_univ x
  have hy_mem : y ∈ ⋃ h : Fin H, P h := hunion.symm ▸ mem_univ y
  rcases mem_iUnion.mp hx_mem with ⟨h₁, hx₁⟩
  rcases mem_iUnion.mp hy_mem with ⟨h₂, hy₂⟩
  have hhne : h₁ ≠ h₂ := by
    rintro rfl
    have hdist : orbitDist x y = 1 := orbitDist_eq_one_of_stdSchreierGraph_adj hadj
    have hge : (6 : ℕ∞) ≤ orbitDist x y :=
      hsep h₁ x hx₁ y hy₂ hadj.ne (sameOrbit_of_schreierGraph_adj hadj)
    rw [hdist] at hge
    norm_num at hge
  exact ⟨H, P, hclop, hdisj, hunion, hsep, h₁, h₂, hhne, ⟨x, hx₁⟩, ⟨y, hy₂⟩⟩

/-- Sharpness witness: the hypothesis $1 \le d$ in `Descriptive.exists_clopen_marker_bool_intVec`
is necessary because no subset of $F(2^{\mathbb{Z}^n})$ is $0$-orbit-covering. -/
theorem not_isOrbitCovering_zero_bool_intVec (n : ℕ)
    (M : Set (addFreePart Bool (Fin n → ℤ))) :
    ¬ IsOrbitCovering 0 M := by
  intro hcov
  have : Nontrivial (addFreePart Bool (Fin n → ℤ)) := nontrivial_addFreePart_bool_intVec n
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin n → ℤ)))
  rcases hcov x with ⟨y, _, hlt⟩
  simp at hlt

end Witnesses

end Descriptive
