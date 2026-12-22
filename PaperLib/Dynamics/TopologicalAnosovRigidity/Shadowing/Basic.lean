module

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stable and Unstable Sets, Local Product Charts, and Uniform Plaque Contraction

This module develops global and local stable and unstable sets, Euclidean local product charts,
and compact uniform plaque contraction for two-sided expansive homeomorphisms.

## Main declarations

- `Dynamics.stableSet`, `Dynamics.unstableSet`, `Dynamics.localStableSet`,
  `Dynamics.localUnstableSet`, `Dynamics.IsLocalProductChart`: global and `ε`-local stable/unstable
  sets and Euclidean local product charts of `f : X ≃ₜ X`.
- `Dynamics.unstableSet_eq_stableSet_symm`, `Dynamics.stableSet_eq_of_mem`,
  `Dynamics.zpow_mem_stableSet_zpow_iff`, `Dynamics.localUnstableSet_eq_localStableSet_symm`,
  `Dynamics.IsLocalProductChart.symm`: symmetry, equivalence-relation, and iterate-invariance
  properties of global and local plaques and local product charts.
- `Dynamics.IsTwoSidedExpansiveWith.eq_of_mem_localStableSet_inter_localUnstableSet`,
  `Dynamics.IsTwoSidedExpansiveWith.subsingleton_localStableSet_inter_localUnstableSet`,
  `Dynamics.IsTwoSidedExpansiveWith.exists_dist_lt_of_forall_abs_le`,
  `Dynamics.IsTwoSidedExpansiveWith.exists_uniform_plaque_contraction`,
  `Dynamics.IsTwoSidedExpansiveWith.localStableSet_subset_stableSet`,
  `Dynamics.IsTwoSidedExpansiveWith.localUnstableSet_subset_unstableSet`: unique local plaque
  intersection, finite-window separation, uniform plaque contraction, and inclusion of local
  plaques into global stable/unstable sets on compact spaces.

## References

* Mayara Antunes, Bernardo Carvalho, Margoth Tacuri, *Sensitivity, local stable/unstable sets
  and shadowing*, arXiv:2012.08894 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Global stable and unstable sets -/

section StableUnstableSets

variable {X : Type*} [PseudoMetricSpace X]

/-- The global stable set $W^s(x)$ of $x$ under $f : X \simeq_t X$, consisting of all points $y$
whose forward iterates asymptotically approach those of $x$ as $n \to \infty$. -/
def stableSet (f : X ≃ₜ X) (x : X) : Set X :=
  {y | Filter.Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y)) Filter.atTop (nhds 0)}

/-- Definitional unfolding of `Dynamics.stableSet`. -/
lemma stableSet_def (f : X ≃ₜ X) (x : X) :
    stableSet f x = {y | Filter.Tendsto
      (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y)) Filter.atTop (nhds 0)} := rfl

/-- Membership characterization for the global stable set `Dynamics.stableSet`. -/
@[simp, grind =] lemma mem_stableSet_iff {f : X ≃ₜ X} {x y : X} :
    y ∈ stableSet f x ↔ Filter.Tendsto
      (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y)) Filter.atTop (nhds 0) := Iff.rfl

/-- The global unstable set $W^u(x)$ of $x$ under $f : X \simeq_t X$, consisting of all points $y$
whose backward iterates asymptotically approach those of $x$ as $n \to \infty$. -/
def unstableSet (f : X ≃ₜ X) (x : X) : Set X :=
  {y | Filter.Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y))
    Filter.atTop (nhds 0)}

/-- Definitional unfolding of `Dynamics.unstableSet`. -/
lemma unstableSet_def (f : X ≃ₜ X) (x : X) :
    unstableSet f x = {y | Filter.Tendsto
      (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y)) Filter.atTop (nhds 0)} := rfl

/-- Membership characterization for the global unstable set `Dynamics.unstableSet`. -/
@[simp, grind =] lemma mem_unstableSet_iff {f : X ≃ₜ X} {x y : X} :
    y ∈ unstableSet f x ↔ Filter.Tendsto
      (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y)) Filter.atTop (nhds 0) := Iff.rfl

/-- Global unstable sets of $f$ coincide with global stable sets of $f^{-1}$. -/
theorem unstableSet_eq_stableSet_symm (f : X ≃ₜ X) (x : X) :
    unstableSet f x = stableSet f.symm x := by
  ext y; simp only [mem_unstableSet_iff, mem_stableSet_iff, homeomorph_symm_zpow_apply]

/-- Every point belongs to its own global stable set. -/
theorem mem_stableSet_self (f : X ≃ₜ X) (x : X) : x ∈ stableSet f x := by
  simp only [mem_stableSet_iff, dist_self]; exact tendsto_const_nhds

/-- Membership in global stable sets is symmetric. -/
theorem mem_stableSet_comm {f : X ≃ₜ X} {x y : X} :
    y ∈ stableSet f x ↔ x ∈ stableSet f y := by simp only [mem_stableSet_iff, dist_comm]

/-- Membership in global stable sets is transitive. -/
theorem mem_stableSet_trans {f : X ≃ₜ X} {x y z : X} (hxy : y ∈ stableSet f x)
    (hyz : z ∈ stableSet f y) : z ∈ stableSet f x := by
  rw [mem_stableSet_iff] at hxy hyz ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_triangle ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ((f ^ (n : ℤ)) z)) ?_
  simpa only [add_zero] using hxy.add hyz

/-- If $y \in W^s(x)$, then the global stable sets of $y$ and $x$ coincide. -/
theorem stableSet_eq_of_mem {f : X ≃ₜ X} {x y : X} (hy : y ∈ stableSet f x) :
    stableSet f y = stableSet f x :=
  Set.ext fun _ ↦ ⟨mem_stableSet_trans hy, mem_stableSet_trans (mem_stableSet_comm.mp hy)⟩

/-- Every point belongs to its own global unstable set. -/
theorem mem_unstableSet_self (f : X ≃ₜ X) (x : X) : x ∈ unstableSet f x := by
  rw [unstableSet_eq_stableSet_symm]; exact mem_stableSet_self f.symm x

/-- Membership in global unstable sets is symmetric. -/
theorem mem_unstableSet_comm {f : X ≃ₜ X} {x y : X} :
    y ∈ unstableSet f x ↔ x ∈ unstableSet f y := by
  rw [unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm]; exact mem_stableSet_comm

/-- Membership in global unstable sets is transitive. -/
theorem mem_unstableSet_trans {f : X ≃ₜ X} {x y z : X} (hxy : y ∈ unstableSet f x)
    (hyz : z ∈ unstableSet f y) : z ∈ unstableSet f x := by
  rw [unstableSet_eq_stableSet_symm] at hxy hyz ⊢; exact mem_stableSet_trans hxy hyz

/-- If $y \in W^u(x)$, then the global unstable sets of $y$ and $x$ coincide. -/
theorem unstableSet_eq_of_mem {f : X ≃ₜ X} {x y : X} (hy : y ∈ unstableSet f x) :
    unstableSet f y = unstableSet f x := by
  rw [unstableSet_eq_stableSet_symm] at hy ⊢
  rw [unstableSet_eq_stableSet_symm]; exact stableSet_eq_of_mem hy

/-- Applying $f$ preserves global stable equivalence. -/
theorem apply_mem_stableSet_apply_iff {f : X ≃ₜ X} {x y : X} :
    f y ∈ stableSet f (f x) ↔ y ∈ stableSet f x := by
  rw [mem_stableSet_iff, mem_stableSet_iff]
  have hshift : (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) (f x)) ((f ^ (n : ℤ)) (f y))) =
      fun n : ℕ ↦ dist ((f ^ ((n + 1 : ℕ) : ℤ)) x) ((f ^ ((n + 1 : ℕ) : ℤ)) y) := by
    funext n
    have hstep : ∀ z : X, (f ^ ((n + 1 : ℕ) : ℤ)) z = (f ^ (n : ℤ)) (f z) := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
    rw [hstep x, hstep y]
  rw [hshift]
  exact Filter.tendsto_add_atTop_iff_nat
    (f := fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y)) 1

private lemma natCast_zpow_mem_stableSet_iff {f : X ≃ₜ X} (k : ℕ) {x y : X} :
    (f ^ (k : ℤ)) y ∈ stableSet f ((f ^ (k : ℤ)) x) ↔ y ∈ stableSet f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ z : X, (f ^ ((k + 1 : ℕ) : ℤ)) z = f ((f ^ (k : ℤ)) z) := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
    rw [hstep x, hstep y, apply_mem_stableSet_apply_iff, ih]

/-- Every integer iterate $f^m$ preserves global stable equivalence. -/
theorem zpow_mem_stableSet_zpow_iff {f : X ≃ₜ X} (m : ℤ) {x y : X} :
    (f ^ m) y ∈ stableSet f ((f ^ m) x) ↔ y ∈ stableSet f x := by
  cases m with
  | ofNat k => exact natCast_zpow_mem_stableSet_iff k
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl,
      ← natCast_zpow_mem_stableSet_iff (k + 1) (f := f)]
    simp only [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]

/-- Pulling back $W^s(f^m x)$ along $f^m$ recovers $W^s(x)$. -/
theorem preimage_zpow_stableSet (f : X ≃ₜ X) (m : ℤ) (x : X) :
    ⇑(f ^ m) ⁻¹' stableSet f ((f ^ m) x) = stableSet f x :=
  Set.ext fun _ ↦ zpow_mem_stableSet_zpow_iff m

/-- Every integer iterate $f^m$ preserves global unstable equivalence. -/
theorem zpow_mem_unstableSet_zpow_iff {f : X ≃ₜ X} (m : ℤ) {x y : X} :
    (f ^ m) y ∈ unstableSet f ((f ^ m) x) ↔ y ∈ unstableSet f x := by
  rw [unstableSet_eq_stableSet_symm, unstableSet_eq_stableSet_symm,
    show (f ^ m) x = (f.symm ^ (-m)) x by rw [homeomorph_symm_zpow_apply, neg_neg],
    show (f ^ m) y = (f.symm ^ (-m)) y by rw [homeomorph_symm_zpow_apply, neg_neg]]
  exact zpow_mem_stableSet_zpow_iff (-m)

/-- Pulling back $W^u(f^m x)$ along $f^m$ recovers $W^u(x)$. -/
theorem preimage_zpow_unstableSet (f : X ≃ₜ X) (m : ℤ) (x : X) :
    ⇑(f ^ m) ⁻¹' unstableSet f ((f ^ m) x) = unstableSet f x :=
  Set.ext fun _ ↦ zpow_mem_unstableSet_zpow_iff m

end StableUnstableSets

/-! ### Local stable and unstable plaques and local product charts -/

section LocalPlaquesAndCharts

variable {X : Type*} [PseudoMetricSpace X]

/-- The local stable set $W^s_\varepsilon(x)$ of radius $\varepsilon$ at $x$, consisting of points
whose forward iterates stay within distance $\varepsilon$ of those of $x$ for all
$n \in \mathbb{N}$. -/
def localStableSet (f : X ≃ₜ X) (ε : ℝ) (x : X) : Set X :=
  {y | ∀ n : ℕ, dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ ε}

/-- Definitional unfolding of `Dynamics.localStableSet`. -/
lemma localStableSet_def (f : X ≃ₜ X) (ε : ℝ) (x : X) :
    localStableSet f ε x = {y | ∀ n : ℕ, dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ ε} := rfl

/-- Membership characterization for the local stable plaque `Dynamics.localStableSet`. -/
@[simp, grind =] lemma mem_localStableSet_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ localStableSet f ε x ↔ ∀ n : ℕ, dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ ε := Iff.rfl

/-- For $\varepsilon \ge 0$, every point belongs to $W^s_\varepsilon(x)$. -/
theorem mem_localStableSet_self {f : X ≃ₜ X} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    x ∈ localStableSet f ε x := fun _ ↦ by simpa only [dist_self] using hε

/-- Membership in local stable sets is symmetric. -/
theorem mem_localStableSet_comm {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ localStableSet f ε x ↔ x ∈ localStableSet f ε y := by
  simp only [mem_localStableSet_iff, dist_comm]

/-- Local stable sets are monotone in the radius $\varepsilon$. -/
theorem localStableSet_mono {f : X ≃ₜ X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    localStableSet f ε₁ x ⊆ localStableSet f ε₂ x := fun _ hy n ↦ (hy n).trans hε

/-- The local unstable set $W^u_\varepsilon(x)$ of radius $\varepsilon$ at $x$, consisting of points
whose backward iterates stay within distance $\varepsilon$ of those of $x$ for all
$n \in \mathbb{N}$. -/
def localUnstableSet (f : X ≃ₜ X) (ε : ℝ) (x : X) : Set X :=
  {y | ∀ n : ℕ, dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ ε}

/-- Definitional unfolding of `Dynamics.localUnstableSet`. -/
lemma localUnstableSet_def (f : X ≃ₜ X) (ε : ℝ) (x : X) : localUnstableSet f ε x =
    {y | ∀ n : ℕ, dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ ε} := rfl

/-- Membership characterization for the local unstable plaque `Dynamics.localUnstableSet`. -/
@[simp, grind =] lemma mem_localUnstableSet_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ localUnstableSet f ε x ↔ ∀ n : ℕ, dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ ε :=
  Iff.rfl

/-- Local unstable plaques of $f$ coincide with local stable plaques of $f^{-1}$. -/
theorem localUnstableSet_eq_localStableSet_symm (f : X ≃ₜ X) (ε : ℝ) (x : X) :
    localUnstableSet f ε x = localStableSet f.symm ε x := by
  ext y; simp only [mem_localUnstableSet_iff, mem_localStableSet_iff, homeomorph_symm_zpow_apply]

/-- For $\varepsilon \ge 0$, every point belongs to $W^u_\varepsilon(x)$. -/
theorem mem_localUnstableSet_self {f : X ≃ₜ X} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    x ∈ localUnstableSet f ε x := by
  rw [localUnstableSet_eq_localStableSet_symm]; exact mem_localStableSet_self hε x

/-- Membership in local unstable sets is symmetric. -/
theorem mem_localUnstableSet_comm {f : X ≃ₜ X} {ε : ℝ} {x y : X} :
    y ∈ localUnstableSet f ε x ↔ x ∈ localUnstableSet f ε y := by
  rw [localUnstableSet_eq_localStableSet_symm, localUnstableSet_eq_localStableSet_symm]
  exact mem_localStableSet_comm

/-- Local unstable sets are monotone in the radius $\varepsilon$. -/
theorem localUnstableSet_mono {f : X ≃ₜ X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    localUnstableSet f ε₁ x ⊆ localUnstableSet f ε₂ x := fun _ hy n ↦ (hy n).trans hε

/-- An open embedding $h : \mathbb{R}^r \times \mathbb{R}^u \to X$ is a local product chart of
plaque scale $\varepsilon$ for $f : X \simeq_t X$ if its horizontal slices map onto local stable
plaques intersected with $\mathrm{range}(h)$ and its vertical slices map onto local unstable plaques
intersected with $\mathrm{range}(h)$. -/
def IsLocalProductChart (r u : ℕ) (f : X ≃ₜ X) (ε : ℝ)
    (h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X) : Prop :=
  Topology.IsOpenEmbedding h ∧
    ∀ (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin u)),
      h '' (Set.univ ×ˢ {b}) = localStableSet f ε (h (a, b)) ∩ Set.range h ∧
        h '' ({a} ×ˢ Set.univ) = localUnstableSet f ε (h (a, b)) ∩ Set.range h

/-- Definitional unfolding of `Dynamics.IsLocalProductChart`. -/
lemma isLocalProductChart_def (r u : ℕ) (f : X ≃ₜ X) (ε : ℝ)
    (h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X) :
    IsLocalProductChart r u f ε h = (Topology.IsOpenEmbedding h ∧
      ∀ (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin u)),
        h '' (Set.univ ×ˢ {b}) = localStableSet f ε (h (a, b)) ∩ Set.range h ∧
          h '' ({a} ×ˢ Set.univ) = localUnstableSet f ε (h (a, b)) ∩ Set.range h) := rfl

/-- Characterization of `Dynamics.IsLocalProductChart` as an open embedding sending horizontal and
vertical slices onto local stable and unstable plaques inside its range. -/
@[simp, grind =] lemma isLocalProductChart_iff {r u : ℕ} {f : X ≃ₜ X} {ε : ℝ}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X} :
    IsLocalProductChart r u f ε h ↔ Topology.IsOpenEmbedding h ∧
      ∀ (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin u)),
        h '' (Set.univ ×ˢ {b}) = localStableSet f ε (h (a, b)) ∩ Set.range h ∧
          h '' ({a} ×ˢ Set.univ) = localUnstableSet f ε (h (a, b)) ∩ Set.range h := Iff.rfl

/-- Swapping the two Euclidean factors turns a local product chart of type $(r, u)$ for $f$ into a
local product chart of type $(u, r)$ for $f^{-1}$. -/
theorem IsLocalProductChart.symm {r u : ℕ} {f : X ≃ₜ X} {ε : ℝ}
    {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X}
    (hh : IsLocalProductChart r u f ε h) :
    IsLocalProductChart u r f.symm ε (h ∘ Prod.swap) := by
  have hswap :=
    (Homeomorph.prodComm (EuclideanSpace ℝ (Fin u)) (EuclideanSpace ℝ (Fin r))).isOpenEmbedding
  have hrange : Set.range (h ∘ Prod.swap) = Set.range h :=
    Prod.swap_bijective.surjective.range_comp h
  refine ⟨hh.1.comp hswap, fun b a ↦ ?_⟩
  obtain ⟨hs, hu⟩ := hh.2 a b
  have himg₁ : (h ∘ Prod.swap) '' (Set.univ ×ˢ {a}) = h '' ({a} ×ˢ Set.univ) := by
    rw [Set.image_comp]; congr 1; ext ⟨x, y⟩; simp [eq_comm]
  have himg₂ : (h ∘ Prod.swap) '' ({b} ×ˢ Set.univ) = h '' (Set.univ ×ˢ {b}) := by
    rw [Set.image_comp]; congr 1; ext ⟨x, y⟩; simp [eq_comm]
  exact ⟨by rw [himg₁, hu, hrange, ← localUnstableSet_eq_localStableSet_symm]; rfl,
    by rw [himg₂, hs, hrange, localUnstableSet_eq_localStableSet_symm]; rfl⟩

/-- If $f$ is two-sided expansive with constant $c$ and $2 \varepsilon \le c$, then any local stable
plaque of radius $\varepsilon$ and local unstable plaque of radius $\varepsilon$ intersect in at
most one point. -/
theorem IsTwoSidedExpansiveWith.eq_of_mem_localStableSet_inter_localUnstableSet {c ε : ℝ}
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansiveWith c f) (hε : 2 * ε ≤ c) {x y z₁ z₂ : X}
    (hz₁ : z₁ ∈ localStableSet f ε x ∩ localUnstableSet f ε y)
    (hz₂ : z₂ ∈ localStableSet f ε x ∩ localUnstableSet f ε y) : z₁ = z₂ :=
  hf.2 fun n ↦ by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast]
      linarith [dist_triangle_left ((f ^ (m : ℤ)) z₁) ((f ^ (m : ℤ)) z₂) ((f ^ (m : ℤ)) x),
        hz₁.1 m, hz₂.1 m]
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl]
      linarith [dist_triangle_left ((f ^ (-((m + 1 : ℕ) : ℤ))) z₁)
        ((f ^ (-((m + 1 : ℕ) : ℤ))) z₂) ((f ^ (-((m + 1 : ℕ) : ℤ))) y),
        hz₁.2 (m + 1), hz₂.2 (m + 1)]

/-- Under `IsTwoSidedExpansiveWith c f` and $2 \varepsilon \le c$, every intersection
$W^s_\varepsilon(x) \cap W^u_\varepsilon(y)$ is a subsingleton. -/
theorem IsTwoSidedExpansiveWith.subsingleton_localStableSet_inter_localUnstableSet {c ε : ℝ}
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansiveWith c f) (hε : 2 * ε ≤ c) (x y : X) :
    (localStableSet f ε x ∩ localUnstableSet f ε y).Subsingleton := fun _ hz₁ _ hz₂ ↦
  hf.eq_of_mem_localStableSet_inter_localUnstableSet hε hz₁ hz₂

end LocalPlaquesAndCharts

/-! ### Compact uniform plaque contraction for two-sided expansive homeomorphisms -/

section UniformPlaqueContraction

variable {M : Type*} [PseudoMetricSpace M] [CompactSpace M]

/-- Finite-window separation modulus on a compact space: for $\varepsilon \le c$ and $\eta > 0$,
some $N \in \mathbb{N}$ forces $\mathrm{dist}(x, y) < \eta$ whenever
$\mathrm{dist}(f^k x, f^k y) \le \varepsilon$ for all $|k| \le N$. -/
theorem IsTwoSidedExpansiveWith.exists_dist_lt_of_forall_abs_le {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) {ε η : ℝ} (hε : ε ≤ c) (hη : 0 < η) :
    ∃ N : ℕ, ∀ x y : M,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε) → dist x y < η := by
  by_contra! hcontra
  choose xSeq ySeq hwin hge using hcontra
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun N : ℕ ↦ (xSeq N, ySeq N)) (fun _ ↦ Set.mem_univ _)
  have hdist_zero : dist x₀ y₀ ≥ η :=
    ge_of_tendsto ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tend)
      (Filter.Eventually.of_forall fun n ↦ hge (φ n))
  have hall : ∀ k : ℤ, dist ((f ^ k) x₀) ((f ^ k) y₀) ≤ c := fun k ↦ by
    have hcont : Continuous fun p : M × M ↦ dist ((f ^ k) p.1) ((f ^ k) p.2) :=
      ((f ^ k).continuous.comp continuous_fst).dist ((f ^ k).continuous.comp continuous_snd)
    refine (le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_).trans hε
    filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn
    have h1 : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    have h2 : k.natAbs ≤ φ n := hn.trans (hφ_mono.id_le n)
    exact hwin (φ n) k (by omega)
  rw [hf.2 hall, dist_self] at hdist_zero; linarith

/-- Uniform forward and backward contraction on local stable and unstable plaques of radius
$\varepsilon \le c$ on a compact space. -/
theorem IsTwoSidedExpansiveWith.exists_uniform_plaque_contraction {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) {ε η : ℝ} (hε : ε ≤ c) (hη : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x : M,
      (∀ w ∈ localStableSet f ε x, dist ((f ^ (m : ℤ)) w) ((f ^ (m : ℤ)) x) < η) ∧
        (∀ w ∈ localUnstableSet f ε x, dist ((f ^ (-(m : ℤ))) w) ((f ^ (-(m : ℤ))) x) < η) := by
  obtain ⟨N, hN⟩ := hf.exists_dist_lt_of_forall_abs_le hε hη
  refine ⟨N, fun m hm x ↦ ⟨fun w hw ↦ hN _ _ fun k hk ↦ ?_, fun w hw ↦ hN _ _ fun k hk ↦ ?_⟩⟩
  · rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, dist_comm]
    have habs := abs_le.mp hk
    rw [show k + (m : ℤ) = ((k + (m : ℤ)).toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm]
    exact hw (k + (m : ℤ)).toNat
  · rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, dist_comm]
    have habs := abs_le.mp hk
    have hto : (((m : ℤ) - k).toNat : ℤ) = (m : ℤ) - k := Int.toNat_of_nonneg (by omega)
    rw [show k + -(m : ℤ) = -(((m : ℤ) - k).toNat : ℤ) by omega]
    exact hw ((m : ℤ) - k).toNat

/-- On a compact space, every local stable plaque of radius $\varepsilon \le c$ is contained in the
global stable set $W^s(x)$. -/
theorem IsTwoSidedExpansiveWith.localStableSet_subset_stableSet {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) {ε : ℝ} (hε : ε ≤ c) (x : M) :
    localStableSet f ε x ⊆ stableSet f x := fun w hw ↦ by
  rw [mem_stableSet_iff, Metric.tendsto_atTop]; intro η hη
  obtain ⟨N, hN⟩ := hf.exists_uniform_plaque_contraction hε hη
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]; exact (hN n hn x).1 w hw⟩

/-- On a compact space, every local unstable plaque of radius $\varepsilon \le c$ is contained in
the global unstable set $W^u(x)$. -/
theorem IsTwoSidedExpansiveWith.localUnstableSet_subset_unstableSet {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) {ε : ℝ} (hε : ε ≤ c) (x : M) :
    localUnstableSet f ε x ⊆ unstableSet f x := fun w hw ↦ by
  rw [unstableSet_eq_stableSet_symm]; rw [localUnstableSet_eq_localStableSet_symm] at hw
  exact (isTwoSidedExpansiveWith_symm_iff.mpr hf).localStableSet_subset_stableSet hε x hw

end UniformPlaqueContraction

end Dynamics
