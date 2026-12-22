module

public import PaperLib.Geometry.Convex.ClosedBoundedConvex
public import PaperLib.Geometry.Convex.SupportFunction

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Support Functions and Rådström Isometric Embeddings on Closed Bounded Convex Sets

This module develops support functions, Minkowski–Rådström cancellation, continuous linear
pushforwards, and ball and sphere Rådström isometric embeddings for `ClosedBoundedConvex V` in an
arbitrary real normed (or seminormed) vector space `V` without compactness hypotheses (under
standard Lean axioms):

- **Support functions and pushforwards**: `ClosedBoundedConvex.supportFun`, sublinearity,
  `normSet`-Lipschitz continuity, closure-Minkowski additivity (`supportFun_add`), closed-ball
  evaluation (`supportFun_closedBall`), and continuous linear pushforward `ClosedBoundedConvex.map`
  with `supportFun_map` and `lipschitzWith_map`.
- **Cancellation and Hausdorff identities**: support-function order characterization, Rådström
  cancellation (`instIsCancelAdd`), unconditional dual unit-ball Hausdorff identity
  (`dist_eq_sSup_closedBall_abs_supportFun_sub`), `[Nontrivial V]` dual unit-sphere identity
  (`dist_eq_sSup_sphere_abs_supportFun_sub`), and `dist_closedBall`.
- **Rådström embeddings and operator lifts**: `radstromEmbedding` on `Metric.closedBall 0 1`
  (unconditional isometry, `norm_radstromEmbedding_eq_normSet`, closed range under completeness,
  `singletonRadstromLI`, and norm-preserving lift `radstromMapL`), `sphereRadstromEmbedding` on
  `Metric.sphere 0 1` with `radstromToSphereL` and `sphereToRadstromLI`, `ConvexBody`
  compatibility, and `PUnit` / `ℝ` / `EuclideanSpace ℝ (Fin 2)` / `lp` witnesses.

## Main declarations

- `ClosedBoundedConvex.supportFun`, `ClosedBoundedConvex.supportFun_add`,
  `ClosedBoundedConvex.supportFun_closedBall`, `ClosedBoundedConvex.map`,
  `ClosedBoundedConvex.supportFun_map`, `ClosedBoundedConvex.lipschitzWith_map`.
- `ClosedBoundedConvex.le_iff_forall_supportFun_le`, `ClosedBoundedConvex.instIsCancelAdd`,
  `ClosedBoundedConvex.dist_eq_sSup_closedBall_abs_supportFun_sub`,
  `ClosedBoundedConvex.dist_eq_sSup_sphere_abs_supportFun_sub`,
  `ClosedBoundedConvex.dist_closedBall`.
- `ClosedBoundedConvex.radstromEmbedding`, `ClosedBoundedConvex.isometry_radstromEmbedding`,
  `ClosedBoundedConvex.norm_radstromEmbedding_eq_normSet`,
  `ClosedBoundedConvex.singletonRadstromLI`, `ClosedBoundedConvex.radstromMapL`,
  `ClosedBoundedConvex.norm_radstromMapL`.
- `ClosedBoundedConvex.sphereRadstromEmbedding`, `ClosedBoundedConvex.radstromToSphereL`,
  `ClosedBoundedConvex.sphereToRadstromLI`, `ClosedBoundedConvex.isometry_sphereRadstromEmbedding`,
  `ConvexBody.radstromEmbedding_toClosedBoundedConvex`.

## References

* V. Kadets, O. Zavarzina, *Strong Law of Large Numbers for Random Sets in Banach spaces*,
  arXiv:2410.04832 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology NNReal ENNReal

namespace ClosedBoundedConvex

variable {V W U : Type*}

/-! ### Private Analytic and Topological Helpers -/

private lemma dual_norm_eq_zero_iff [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f : StrongDual ℝ V} : ‖f‖ = 0 ↔ f = 0 :=
  ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦
      norm_le_zero_iff.mp ((f.le_opNorm x).trans (by simp [h])),
    fun h ↦ by simp [h]⟩

private lemma dual_norm_pos [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f : StrongDual ℝ V} (hf : f ≠ 0) : 0 < ‖f‖ :=
  lt_of_le_of_ne (norm_nonneg f) fun h ↦ hf (dual_norm_eq_zero_iff.mp h.symm)

private lemma bddAbove_dual_image [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Bornology.IsBounded s) (f : StrongDual ℝ V) :
    BddAbove (f '' s) := by
  obtain ⟨M, _, hM⟩ := hs.exists_pos_norm_le
  exact ⟨‖f‖ * M, fun _ ⟨x, hx, h⟩ ↦ h ▸ (Real.le_norm_self _).trans
    ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg f)))⟩

private lemma csSup_smul_image_of_nonneg {X : Type*} {S : Set X} (hS_ne : S.Nonempty)
    {φ : X → ℝ} (hbdd : BddAbove (φ '' S)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * φ x) '' S) = c * sSup (φ '' S) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    have himg : (fun x : X ↦ (0 : ℝ) * φ x) '' S = {(0 : ℝ)} := by
      ext y; simp only [mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, zero_mul, csSup_singleton]
  · have hbdd_c : BddAbove ((fun x ↦ c * φ x) '' S) := ⟨c * sSup (φ '' S), fun _ ⟨x, hx, h⟩ ↦
      h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le⟩
    refine le_antisymm (csSup_le (hS_ne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸
      mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le) ?_
    rw [← le_inv_mul_iff₀ hc_pos]; refine csSup_le (hS_ne.image φ) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
    rw [le_inv_mul_iff₀ hc_pos]; exact le_csSup hbdd_c ⟨x, hx, rfl⟩

private lemma csSup_image_closure [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) (f : StrongDual ℝ V) :
    sSup (f '' closure s) = sSup (f '' s) := by
  have hbdd_cl := bddAbove_dual_image hs_bdd.closure f
  have hbdd := bddAbove_dual_image hs_bdd f
  refine le_antisymm ?_ (csSup_le_csSup hbdd_cl (hs_ne.image f) (image_mono subset_closure))
  exact csSup_le (hs_ne.closure.image f) fun _ hy ↦
    closure_minimal (fun _ hr ↦ le_csSup hbdd hr) isClosed_Iic
      (image_closure_subset_closure_image f.continuous hy)

private lemma csSup_add_sets {E₁ E₂ : Set ℝ} (h₁_ne : E₁.Nonempty) (h₂_ne : E₂.Nonempty)
    (h₁_bdd : BddAbove E₁) (h₂_bdd : BddAbove E₂) :
    sSup (E₁ + E₂) = sSup E₁ + sSup E₂ := by
  have h_bdd : BddAbove (E₁ + E₂) := ⟨sSup E₁ + sSup E₂, fun _ ⟨r₁, hr₁, r₂, hr₂, h⟩ ↦ h ▸
    add_le_add (le_csSup h₁_bdd hr₁) (le_csSup h₂_bdd hr₂)⟩
  refine le_antisymm (csSup_le (h₁_ne.add h₂_ne) fun _ ⟨r₁, hr₁, r₂, hr₂, h⟩ ↦ h ▸
    add_le_add (le_csSup h₁_bdd hr₁) (le_csSup h₂_bdd hr₂))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨r₁, hr₁, hlt₁⟩ := (lt_csSup_iff h₁_bdd h₁_ne).mp (sub_lt_self (sSup E₁) (half_pos hε))
  obtain ⟨r₂, hr₂, hlt₂⟩ := (lt_csSup_iff h₂_bdd h₂_ne).mp (sub_lt_self (sSup E₂) (half_pos hε))
  linarith [le_csSup h_bdd (Set.add_mem_add hr₁ hr₂)]

private lemma closure_image_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) (s : Set X) : closure (g '' closure s) = closure (g '' s) :=
  subset_antisymm (closure_minimal (image_closure_subset_closure_image hg) isClosed_closure)
    (closure_mono (image_mono subset_closure))

private lemma closure_add_closure_both [SeminormedAddCommGroup V] (s t : Set V) :
    closure (closure s + closure t) = closure (s + t) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (add_subset_add subset_closure subset_closure))
  rw [← add_image_prod, ← closure_prod_eq]
  exact (image_closure_subset_closure_image continuous_add).trans_eq (by rw [add_image_prod])

private lemma sSup_closedBall_zero_one_eq_norm [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : StrongDual ℝ V) : sSup (f '' Metric.closedBall (0 : V) 1) = ‖f‖ := by
  have hne := (Metric.nonempty_closedBall (x := (0 : V)).mpr zero_le_one).image f
  have hbdd : ∀ y ∈ f '' Metric.closedBall (0 : V) 1, y ≤ ‖f‖ := fun _ ⟨x, hx, h⟩ ↦ h ▸
    (le_abs_self _).trans (f.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx))
  refine le_antisymm (csSup_le hne hbdd) ?_; rw [← f.sSup_unitClosedBall_eq_norm]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
  have hneg : -x ∈ Metric.closedBall (0 : V) 1 := by
    simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
  dsimp only; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_csSup ⟨‖f‖, hbdd⟩ ⟨-x, hneg, rfl⟩, map_neg f x],
    le_csSup ⟨‖f‖, hbdd⟩ ⟨x, hx, rfl⟩⟩

/-! ### Support Functions and Closure-Minkowski Calculus -/

section SupportFun
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The support function $h_A(f) = \sup \{ f(x) \mid x \in A \}$ of a closed bounded convex set. -/
noncomputable def supportFun (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) : ℝ :=
  sSup (f '' (A : Set V))

theorem supportFun_def (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    A.supportFun f = sSup (f '' (A : Set V)) := by rfl

/-- For every $f \in V^*$, the image $f(A) \subseteq \mathbb{R}$ is nonempty. -/
theorem image_nonempty (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    (f '' (A : Set V)).Nonempty := A.nonempty.image f

/-- For every $f \in V^*$, the image $f(A) \subseteq \mathbb{R}$ is bounded above. -/
theorem bddAbove_image (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    BddAbove (f '' (A : Set V)) := bddAbove_dual_image A.isBounded f

/-- Every point $x \in A$ satisfies $f(x) \le h_A(f)$. -/
theorem apply_le_supportFun {A : ClosedBoundedConvex V} (f : StrongDual ℝ V) {x : V}
    (hx : x ∈ A) : f x ≤ A.supportFun f := le_csSup (A.bddAbove_image f) ⟨x, hx, rfl⟩

/-- Upper-bound characterization: $h_A(f) \le c \iff \forall x \in A,\; f(x) \le c$. -/
theorem supportFun_le_iff {A : ClosedBoundedConvex V} {f : StrongDual ℝ V} {c : ℝ} :
    A.supportFun f ≤ c ↔ ∀ x ∈ A, f x ≤ c := by
  rw [supportFun_def, csSup_le_iff (A.bddAbove_image f) (A.image_nonempty f), forall_mem_image]
  rfl

/-- Strict lower-bound characterization: $c < h_A(f) \iff \exists x \in A,\; c < f(x)$. -/
theorem lt_supportFun_iff {A : ClosedBoundedConvex V} {f : StrongDual ℝ V} {c : ℝ} :
    c < A.supportFun f ↔ ∃ x ∈ A, c < f x := by
  rw [supportFun_def, lt_csSup_iff (A.bddAbove_image f) (A.image_nonempty f), exists_mem_image]
  rfl

/-- Taking `ofBoundedConvex` does not change the supremum of any continuous linear functional. -/
@[simp, grind =]
theorem supportFun_ofBoundedConvex (s : Set V) (hs_conv : Convex ℝ s)
    (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty) (f : StrongDual ℝ V) :
    (ofBoundedConvex s hs_conv hs_bdd hs_ne).supportFun f = sSup (f '' s) := by
  rw [supportFun_def, coe_ofBoundedConvex]; exact csSup_image_closure hs_ne hs_bdd f

/-- Evaluating the support function at the zero functional yields `0`. -/
@[simp, grind =]
theorem supportFun_zero_right (A : ClosedBoundedConvex V) : A.supportFun 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  exact le_antisymm (A.supportFun_le_iff.mpr fun _ _ ↦ le_rfl)
    (by simpa using A.apply_le_supportFun 0 hx₀)

/-- Positive homogeneity of the support function: $h_A(c f) = c \, h_A(f)$ for $c \ge 0$. -/
theorem supportFun_smul_of_nonneg (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) {c : ℝ}
    (hc : 0 ≤ c) : A.supportFun (c • f) = c * A.supportFun f :=
  csSup_smul_image_of_nonneg A.nonempty (A.bddAbove_image f) hc

/-- Subadditivity of the support function: $h_A(f + g) \le h_A(f) + h_A(g)$. -/
theorem supportFun_add_le (A : ClosedBoundedConvex V) (f g : StrongDual ℝ V) :
    A.supportFun (f + g) ≤ A.supportFun f + A.supportFun g :=
  A.supportFun_le_iff.mpr fun _ hx ↦
    add_le_add (A.apply_le_supportFun f hx) (A.apply_le_supportFun g hx)

/-- The support function $h_A \colon V^* \to \mathbb{R}$ is convex on $V^*$. -/
theorem convexOn_supportFun (A : ClosedBoundedConvex V) : ConvexOn ℝ Set.univ A.supportFun :=
  ⟨convex_univ, fun f _ g _ a b ha hb _ ↦ (A.supportFun_add_le (a • f) (b • g)).trans_eq
    (by rw [A.supportFun_smul_of_nonneg f ha, A.supportFun_smul_of_nonneg g hb, smul_eq_mul,
      smul_eq_mul])⟩

/-- Monotonicity of `supportFun` with respect to subset inclusion on `ClosedBoundedConvex V`. -/
theorem supportFun_mono {A B : ClosedBoundedConvex V} (h : A ≤ B) (f : StrongDual ℝ V) :
    A.supportFun f ≤ B.supportFun f :=
  A.supportFun_le_iff.mpr fun _ hx ↦ B.apply_le_supportFun f (h hx)

/-- Lipschitz bound $|h_A(f) - h_A(g)| \le \mathrm{normSet}(A) \, \|f - g\|$ on the dual space. -/
theorem abs_supportFun_sub_le (A : ClosedBoundedConvex V) (f g : StrongDual ℝ V) :
    |A.supportFun f - A.supportFun g| ≤ normSet (A : Set V) * ‖f - g‖ := by
  have hstep : ∀ φ ψ : StrongDual ℝ V,
      A.supportFun φ - A.supportFun ψ ≤ normSet (A : Set V) * ‖φ - ψ‖ := fun φ ψ ↦ by
    rw [sub_le_iff_le_add']; refine A.supportFun_le_iff.mpr fun x hx ↦ ?_
    rw [show φ x = ψ x + (φ - ψ) x by simp]
    exact add_le_add (A.apply_le_supportFun ψ hx) ((Real.le_norm_self _).trans
      (((φ - ψ).le_opNorm x).trans ((mul_le_mul_of_nonneg_left (norm_le_normSet A.isBounded hx)
        (norm_nonneg _)).trans_eq (mul_comm _ _))))
  exact abs_sub_le_iff.mpr ⟨hstep f g, by simpa [norm_sub_rev] using hstep g f⟩

/-- Norm bound $|h_A(f)| \le \mathrm{normSet}(A) \, \|f\|$ for every $f \in V^*$. -/
theorem abs_supportFun_le (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    |A.supportFun f| ≤ normSet (A : Set V) * ‖f‖ := by simpa using A.abs_supportFun_sub_le f 0

private lemma abs_supportFun_le_of_norm_le_one (A : ClosedBoundedConvex V) {f : StrongDual ℝ V}
    (hf : ‖f‖ ≤ 1) : |A.supportFun f| ≤ normSet (A : Set V) :=
  (A.abs_supportFun_le f).trans (mul_le_of_le_one_right (normSet_nonneg A.nonempty A.isBounded) hf)

/-- Support functions are additive under closure-Minkowski addition:
$h_{A + B}(f) = h_A(f) + h_B(f)$. -/
@[simp, grind =]
theorem supportFun_add (A B : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    (A + B).supportFun f = A.supportFun f + B.supportFun f := by
  have h_bdd_sum : Bornology.IsBounded ((A : Set V) + (B : Set V)) := by
    obtain ⟨M₁, _, hM₁⟩ := A.isBounded.exists_pos_norm_le
    obtain ⟨M₂, _, hM₂⟩ := B.isBounded.exists_pos_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := M₁ + M₂)).subset ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le x y).trans (add_le_add (hM₁ x hx) (hM₂ y hy))
  rw [supportFun_def, coe_add, csSup_image_closure (A.nonempty.add B.nonempty) h_bdd_sum f]
  have himg : f '' ((A : Set V) + (B : Set V)) = f '' (A : Set V) + f '' (B : Set V) := by
    ext r; simp only [mem_image, Set.mem_add]
    exact ⟨fun ⟨_, ⟨x, hx, y, hy, hxy⟩, hr⟩ ↦
        ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hr ▸ hxy ▸ (map_add f x y).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩ ↦
        ⟨x + y, ⟨x, hx, y, hy, rfl⟩, hr ▸ map_add f x y⟩⟩
  rw [himg, csSup_add_sets (A.image_nonempty f) (B.image_nonempty f)
    (A.bddAbove_image f) (B.bddAbove_image f), ← supportFun_def, ← supportFun_def]

section T1SupportFun
variable [T1Space V]

/-- The support function of `0 : ClosedBoundedConvex V` (`{0}`) vanishes identically. -/
@[simp, grind =]
theorem supportFun_zero (f : StrongDual ℝ V) : (0 : ClosedBoundedConvex V).supportFun f = 0 := by
  rw [supportFun_def, coe_zero, image_zero, map_zero, csSup_singleton]

/-- The support function of a singleton `{v}` evaluates $f$ at $v$. -/
@[simp, grind =]
theorem supportFun_singleton (v : V) (f : StrongDual ℝ V) :
    (singleton v).supportFun f = f v := by
  rw [supportFun_def, coe_singleton, image_singleton, csSup_singleton]

/-- Support functions commute with finite closure-Minkowski sums. -/
theorem supportFun_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ClosedBoundedConvex V)
    (f : StrongDual ℝ V) : (∑ i ∈ s, F i).supportFun f = ∑ i ∈ s, (F i).supportFun f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Under real scalar dilation $c \in \mathbb{R}$, $h_{c A}(f) = h_A(c f)$. -/
@[simp, grind =]
theorem supportFun_smul (c : ℝ) (A : ClosedBoundedConvex V) (f : StrongDual ℝ V) :
    (c • A).supportFun f = A.supportFun (c • f) := by
  rw [supportFun_def, supportFun_def, coe_smul]
  congr 1; ext r; simp only [mem_image, mem_smul_set, smul_apply, smul_eq_mul]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by simpa using hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, by simpa using hr⟩⟩

/-- For nonnegative scalars $c \ge 0$, $h_{c A}(f) = c \, h_A(f)$. -/
theorem supportFun_smul_eq_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : ClosedBoundedConvex V)
    (f : StrongDual ℝ V) : (c • A).supportFun f = c * A.supportFun f := by
  rw [supportFun_smul, A.supportFun_smul_of_nonneg f hc]

end T1SupportFun
end SupportFun

section ClosedBallSupportFun
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In any real normed space (of arbitrary dimension), the support function of a closed ball
$\overline{B}(x_0, r)$ ($r \ge 0$) is $h_{\overline{B}(x_0, r)}(f) = f(x_0) + r \|f\|$. -/
@[simp, grind =]
theorem supportFun_closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) (f : StrongDual ℝ V) :
    (closedBall x₀ hr).supportFun f = f x₀ + r * ‖f‖ := by
  have hB₁ : (closedBall (0 : V) zero_le_one).supportFun f = ‖f‖ := by
    rw [supportFun_def, coe_closedBall]; exact sSup_closedBall_zero_one_eq_norm f
  have hdecomp : closedBall x₀ hr = singleton x₀ + r • closedBall (0 : V) zero_le_one := by
    refine ClosedBoundedConvex.ext ?_
    rw [coe_closedBall, coe_singleton_add, coe_smul, coe_closedBall]
    ext x; simp only [Metric.mem_closedBall, mem_image, mem_smul_set]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases hr.eq_or_lt with rfl | hr_pos
      · have hx' : x = x₀ := by simpa [dist_le_zero] using hx
        exact ⟨0, ⟨0, by simp, smul_zero _⟩, by simp [hx']⟩
      · refine ⟨x - x₀, ⟨r⁻¹ • (x - x₀), ?_, smul_inv_smul₀ hr_pos.ne' _⟩, add_sub_cancel _ _⟩
        rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_le_iff₀ hr_pos, mul_one, ← dist_eq_norm]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [dist_zero_right] at hz
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_of_le_one_right hr hz
  rw [hdecomp, supportFun_add, supportFun_singleton, supportFun_smul_eq_mul_of_nonneg hr, hB₁]

end ClosedBallSupportFun

/-! ### Continuous Linear Operator Pushforward -/

section Map

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pushforward $\overline{T(A)}$ of a closed bounded convex set along $T \colon V \to_L W$. -/
def map (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) : ClosedBoundedConvex W :=
  ofBoundedConvex (T '' (A : Set V)) (A.convex.linear_image T.toLinearMap)
    (T.lipschitzWith.isBounded_image A.isBounded) (A.nonempty.image T)

theorem map_def (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) :
    A.map T = ofBoundedConvex (T '' (A : Set V)) (A.convex.linear_image T.toLinearMap)
      (T.lipschitzWith.isBounded_image A.isBounded) (A.nonempty.image T) := by rfl

@[simp, grind =]
theorem coe_map (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) :
    (A.map T : Set W) = closure (T '' (A : Set V)) := by rw [map_def, coe_ofBoundedConvex]

/-- Support function of `A.map T`: $h_{\overline{T(A)}}(g) = h_A(g \circ T)$. -/
@[simp, grind =]
theorem supportFun_map (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) (g : StrongDual ℝ W) :
    (A.map T).supportFun g = A.supportFun (g.comp T) := by
  rw [map_def, supportFun_ofBoundedConvex, supportFun_def, ← Set.image_comp]; rfl

@[simp]
theorem map_id (A : ClosedBoundedConvex V) : A.map (ContinuousLinearMap.id ℝ V) = A :=
  ClosedBoundedConvex.ext <| by simp [A.isClosed.closure_eq]

/-- Functoriality of `ClosedBoundedConvex.map` under composition of continuous linear maps. -/
theorem map_comp [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (S : W →L[ℝ] U) (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) :
    (A.map T).map S = A.map (S.comp T) := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_map, coe_map, coe_map, closure_image_closure S.continuous, ← Set.image_comp]; rfl

/-- `ClosedBoundedConvex.map T` commutes with closure-Minkowski addition. -/
@[simp, grind =]
theorem map_add (T : V →L[ℝ] W) (A B : ClosedBoundedConvex V) :
    (A + B).map T = A.map T + B.map T := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_map, coe_add, coe_add, coe_map, coe_map, closure_image_closure T.continuous,
    closure_add_closure_both]
  congr 1; ext w; simp only [mem_image, Set.mem_add]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, hxy⟩, hw⟩ ↦
      ⟨T x, ⟨x, hx, rfl⟩, T y, ⟨y, hy, rfl⟩, hw ▸ hxy ▸ (_root_.map_add T x y).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩ ↦
      ⟨x + y, ⟨x, hx, y, hy, rfl⟩, hw ▸ _root_.map_add T x y⟩⟩

/-- `ClosedBoundedConvex.map T` is $\|T\|$-Lipschitz with respect to Hausdorff distance. -/
theorem dist_map_le (T : V →L[ℝ] W) (A B : ClosedBoundedConvex V) :
    dist (A.map T) (B.map T) ≤ ‖T‖ * dist A B := by
  rw [← hausdorffDist_coe, coe_map, coe_map, Metric.hausdorffDist_closure]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (‖T‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hdir : ∀ (C D : ClosedBoundedConvex V) (w : W), w ∈ T '' (C : Set V) →
      ∃ z ∈ T '' (D : Set V), dist w z ≤ ‖T‖ * dist C D + ε := by
    rintro C D _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, dxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
      (lt_add_of_pos_right (dist C D) hδ) (C.hausdorffEDist_ne_top D)
    refine ⟨T y, ⟨y, hy, rfl⟩, ?_⟩
    calc
      dist (T x) (T y) = ‖T (x - y)‖ := by rw [dist_eq_norm, ← map_sub]
      _ ≤ ‖T‖ * dist C D + ‖T‖ * δ := by
        rw [← mul_add]
        exact (T.le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_left ((dist_eq_norm x y).symm.trans_lt dxy).le (norm_nonneg T))
      _ ≤ ‖T‖ * dist C D + ε := add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans_eq
          (mul_div_cancel₀ ε (by positivity)))
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (hdir A B) fun w hw ↦ ?_
  rw [dist_comm A B]; exact hdir B A w hw

/-- Packaged `LipschitzWith ‖T‖₊` property for `ClosedBoundedConvex.map T`. -/
theorem lipschitzWith_map (T : V →L[ℝ] W) : LipschitzWith ‖T‖₊ (map T) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by simpa [coe_nnNorm] using dist_map_le T A B

section T1Map
variable [T1Space V] [T1Space W]

/-- `ClosedBoundedConvex.map T` maps `0` (`{0}`) to `0`. -/
@[simp, grind =]
theorem map_zero (T : V →L[ℝ] W) : (0 : ClosedBoundedConvex V).map T = 0 := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_map, coe_zero, coe_zero, image_zero, _root_.map_zero]; exact isClosed_singleton.closure_eq

/-- `ClosedBoundedConvex.map T` maps `{v}` to `{T v}`. -/
@[simp, grind =]
theorem map_singleton (T : V →L[ℝ] W) (v : V) : (singleton v).map T = singleton (T v) := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_map, coe_singleton, coe_singleton, image_singleton]; exact isClosed_singleton.closure_eq

/-- `ClosedBoundedConvex.map T` commutes with real scalar dilation for all $c \in \mathbb{R}$. -/
@[simp, grind =]
theorem map_smul (T : V →L[ℝ] W) (c : ℝ) (A : ClosedBoundedConvex V) :
    (c • A).map T = c • A.map T := by
  refine ClosedBoundedConvex.ext ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [coe_map, coe_smul, coe_smul, coe_map, Set.zero_smul_set A.nonempty,
      Set.zero_smul_set (A.nonempty.image T).closure]
    change closure (T '' {0}) = {0}
    rw [image_singleton, _root_.map_zero]; exact isClosed_singleton.closure_eq
  · rw [coe_map, coe_smul, coe_smul, coe_map]
    have himg : T '' (c • (A : Set V)) = c • (T '' (A : Set V)) := by
      ext w; simp only [mem_image, mem_smul_set]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, by simpa using hw⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, by simpa using hw⟩⟩
    rw [himg]; exact ((Homeomorph.smulOfNeZero c hc).image_closure (T '' (A : Set V))).symm

/-- Nonnegative-scalar specialization of `ClosedBoundedConvex.map_smul`. -/
theorem map_smul_of_nonneg (T : V →L[ℝ] W) {c : ℝ} (_hc : 0 ≤ c) (A : ClosedBoundedConvex V) :
    (c • A).map T = c • A.map T := map_smul T c A

end T1Map
end Map

/-! ### Hahn–Banach Order, Minkowski Cancellation, and Hausdorff Distance Identities -/

section HahnBanach
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Support-function characterization of subset inclusion in `ClosedBoundedConvex V`:
$A \le B \iff \forall f \in V^*,\; h_A(f) \le h_B(f)$. -/
theorem le_iff_forall_supportFun_le {A B : ClosedBoundedConvex V} :
    A ≤ B ↔ ∀ f : StrongDual ℝ V, A.supportFun f ≤ B.supportFun f := by
  refine ⟨fun hAB f ↦ A.supportFun_mono hAB f, fun hle x₀ hx₀ ↦ ?_⟩
  by_contra hx₀B
  obtain ⟨f, u, hfB, hfx₀⟩ := geometric_hahn_banach_closed_point B.convex B.isClosed hx₀B
  linarith [B.supportFun_le_iff.mpr fun y hy ↦ (hfB y hy).le,
    hfx₀.trans_le (A.apply_le_supportFun f hx₀), hle f]

theorem coe_subset_iff_forall_supportFun_le {A B : ClosedBoundedConvex V} :
    (A : Set V) ⊆ B ↔ ∀ f : StrongDual ℝ V, A.supportFun f ≤ B.supportFun f :=
  le_iff_forall_supportFun_le

/-- Two closed bounded convex sets in a real normed space are equal iff their support functions
coincide. -/
theorem eq_iff_supportFun_eq {A B : ClosedBoundedConvex V} :
    A = B ↔ A.supportFun = B.supportFun := by
  rw [le_antisymm_iff, le_iff_forall_supportFun_le, le_iff_forall_supportFun_le, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ f ↦ le_antisymm (h1 f) (h2 f), fun h ↦ ⟨fun f ↦ (h f).le, fun f ↦ (h f).ge⟩⟩

/-- **Rådström order cancellation** on the right: $A + C \le B + C \iff A \le B$. -/
theorem add_le_add_iff_right {A B : ClosedBoundedConvex V} (C : ClosedBoundedConvex V) :
    A + C ≤ B + C ↔ A ≤ B := by
  simp only [le_iff_forall_supportFun_le, supportFun_add, _root_.add_le_add_iff_right]

/-- **Rådström equality cancellation** on the right: $A + C = B + C \iff A = B$. -/
theorem add_right_cancel_iff {A B C : ClosedBoundedConvex V} : A + C = B + C ↔ A = B := by
  rw [le_antisymm_iff, add_le_add_iff_right, add_le_add_iff_right, ← le_antisymm_iff]

/-- **Rådström equality cancellation** on the left: $C + A = C + B \iff A = B$. -/
theorem add_left_cancel_iff {C A B : ClosedBoundedConvex V} : C + A = C + B ↔ A = B := by
  rw [add_comm C A, add_comm C B, add_right_cancel_iff]

/-- `ClosedBoundedConvex V` is a cancellative additive commutative monoid under closure-Minkowski
addition. -/
instance instIsCancelAdd : IsCancelAdd (ClosedBoundedConvex V) where
  add_left_cancel _ _ _ h := add_left_cancel_iff.mp h
  add_right_cancel _ _ _ h := add_right_cancel_iff.mp h

/-- `ClosedBoundedConvex V` reflects `≤` under right closure-Minkowski addition. -/
instance instAddRightReflectLE : AddRightReflectLE (ClosedBoundedConvex V) where
  le_of_add_le_add_right h := (add_le_add_iff_right _).mp h

private lemma bddAbove_closedBall_abs_supportFun_sub (A B : ClosedBoundedConvex V) :
    BddAbove ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
      Metric.closedBall 0 1) :=
  ⟨normSet (A : Set V) + normSet (B : Set V), fun _ ⟨_, hf, h⟩ ↦ h ▸
    (abs_sub _ _).trans (add_le_add
      (abs_supportFun_le_of_norm_le_one A (mem_closedBall_zero_iff.mp hf))
      (abs_supportFun_le_of_norm_le_one B (mem_closedBall_zero_iff.mp hf)))⟩

private lemma infDist_le_sSup_closedBall_abs_supportFun_sub (A B : ClosedBoundedConvex V)
    {x₀ : V} (hx₀ : x₀ ∈ A) :
    Metric.infDist x₀ B ≤ sSup ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
      Metric.closedBall 0 1) := by
  set S := sSup ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
    Metric.closedBall 0 1)
  have hSbdd := bddAbove_closedBall_abs_supportFun_sub A B
  have hS0 : 0 ≤ S :=
    (abs_nonneg _).trans (le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  obtain ⟨xB, hxB⟩ := B.nonempty
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r := S + ε; have hr : 0 < r := by linarith
  set W : Set V := closure ((B : Set V) + Metric.closedBall 0 r)
  have hW_conv : Convex ℝ W := (B.convex.add (convex_closedBall 0 r)).closure
  have hx₀W : x₀ ∈ W := by
    by_contra hx₀_notMem
    obtain ⟨f, u, hfW, hfx₀⟩ :=
      geometric_hahn_banach_closed_point hW_conv isClosed_closure hx₀_notMem
    have hxB_mem : xB ∈ W :=
      subset_closure ⟨xB, hxB, 0, Metric.mem_closedBall_self hr.le, add_zero _⟩
    have hf_ne : f ≠ 0 := by
      rintro rfl
      linarith [show (0 : ℝ) < u by simpa using hfW xB hxB_mem,
        show u < (0 : ℝ) by simpa using hfx₀]
    have hfnorm_pos : 0 < ‖f‖ := dual_norm_pos hf_ne
    set g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfnorm_pos.ne']
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 :=
      mem_closedBall_zero_iff.mpr hg_norm.le
    have hg_le : ∀ y ∈ B, g y + r ≤ ‖f‖⁻¹ * u := fun y hy ↦ by
      have hbz : ∀ z ∈ Metric.closedBall (0 : V) 1, g z ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) := fun z hz ↦ by
        have hrz : r • z ∈ Metric.closedBall (0 : V) r := by
          rw [mem_closedBall_zero_iff] at hz ⊢
          rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
        have hgu : g (y + r • z) < ‖f‖⁻¹ * u := by
          simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left
            (hfW _ (subset_closure ⟨y, hy, r • z, hrz, rfl⟩)) (inv_pos.mpr hfnorm_pos)
        rw [_root_.map_add, _root_.map_smul, smul_eq_mul] at hgu
        rw [le_inv_mul_iff₀ hr, mul_comm r]; linarith
      have hsup : sSup (g '' Metric.closedBall (0 : V) 1) ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) :=
        csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image g)
          fun _ ⟨z, hz, hgz⟩ ↦ hgz ▸ hbz z hz
      rw [sSup_closedBall_zero_one_eq_norm g, hg_norm, le_inv_mul_iff₀ hr, mul_one] at hsup
      linarith
    have hB_sup : B.supportFun g ≤ ‖f‖⁻¹ * u - r :=
      B.supportFun_le_iff.mpr fun y hy ↦ by linarith [hg_le y hy]
    have hgx₀ : ‖f‖⁻¹ * u < g x₀ := by
      simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left hfx₀ (inv_pos.mpr hfnorm_pos)
    have hdiff : r < |A.supportFun g - B.supportFun g| :=
      lt_of_lt_of_le (by linarith [A.apply_le_supportFun g hx₀]) (le_abs_self _)
    linarith [le_csSup hSbdd ⟨g, hg_mem, rfl⟩]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨_, ⟨y, hy, z, hz, rfl⟩, hwdist⟩ := Metric.mem_closure_iff.mp hx₀W δ hδ
  have hzy : dist (y + z) y ≤ r := by simpa [dist_eq_norm, mem_closedBall_zero_iff] using hz
  linarith [Metric.infDist_le_dist_of_mem hy (x := x₀), dist_triangle x₀ (y + z) y]

/-- **Hahn–Banach Hausdorff distance identity (dual closed unit ball)**: unconditionally for every
real normed space `V` and all `A, B : ClosedBoundedConvex V`,
$\mathrm{dist}(A, B) = \sup_{\|f\| \le 1} |h_A(f) - h_B(f)|$. -/
theorem dist_eq_sSup_closedBall_abs_supportFun_sub (A B : ClosedBoundedConvex V) :
    dist A B = sSup ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
      Metric.closedBall 0 1) := by
  have hne : ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
      Metric.closedBall 0 1).Nonempty := (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hSbdd := bddAbove_closedBall_abs_supportFun_sub A B
  have hS0 := (abs_nonneg _).trans (le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [← hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_infDist hS0
      (fun x hx ↦ infDist_le_sSup_closedBall_abs_supportFun_sub A B hx) fun y hy ↦ ?_
    have hsymm : (fun f : StrongDual ℝ V ↦ |B.supportFun f - A.supportFun f|) =
        fun f ↦ |A.supportFun f - B.supportFun f| := funext fun _ ↦ abs_sub_comm _ _
    simpa [hsymm] using infDist_le_sSup_closedBall_abs_supportFun_sub B A hy
  · rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    have hdir : ∀ C D : ClosedBoundedConvex V, C.supportFun f - D.supportFun f ≤ dist C D := by
      intro C D; rw [sub_le_iff_le_add']
      refine C.supportFun_le_iff.mpr fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hy, dxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
        (lt_add_of_pos_right (dist C D) hε) (C.hausdorffEDist_ne_top D)
      rw [show f x = f y + f (x - y) by simp [map_sub], add_assoc]
      exact add_le_add (D.apply_le_supportFun f hy) ((Real.le_norm_self _).trans
        ((f.le_opNorm (x - y)).trans ((mul_le_mul hf1 ((dist_eq_norm x y).symm.trans_lt dxy).le
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))))
    exact abs_sub_le_iff.mpr ⟨hdir A B, by simpa [dist_comm] using hdir B A⟩

/-- The dual unit sphere `Metric.sphere (0 : StrongDual ℝ V) 1` is nonempty iff `V` is
nontrivial. -/
theorem nonempty_sphere_dual_iff :
    (Metric.sphere (0 : StrongDual ℝ V) 1).Nonempty ↔ Nontrivial V := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have hf1 : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf1
    obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by by_contra! h; exact hf_ne (ContinuousLinearMap.ext h)
    exact ⟨⟨v, 0, fun hv0 ↦ hv (hv0 ▸ _root_.map_zero f)⟩⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨g, hg_norm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    exact ⟨g, mem_sphere_zero_iff_norm.mpr hg_norm⟩

/-- **Hahn–Banach Hausdorff distance identity (dual unit sphere)**: when `V` is nontrivial,
$\mathrm{dist}(A, B) = \sup_{\|f\| = 1} |h_A(f) - h_B(f)|$. -/
theorem dist_eq_sSup_sphere_abs_supportFun_sub [Nontrivial V] (A B : ClosedBoundedConvex V) :
    dist A B = sSup ((fun f : StrongDual ℝ V ↦ |A.supportFun f - B.supportFun f|) ''
      Metric.sphere 0 1) := by
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  have h_sph_ne : (Metric.sphere (0 : StrongDual ℝ V) 1).Nonempty :=
    nonempty_sphere_dual_iff.mpr inferInstance
  have hSbdd_ball := bddAbove_closedBall_abs_supportFun_sub A B
  have hSbdd_sph := hSbdd_ball.mono (image_mono Metric.sphere_subset_closedBall)
  refine le_antisymm ?_ (csSup_le_csSup hSbdd_ball (h_sph_ne.image _)
    (image_mono Metric.sphere_subset_closedBall))
  obtain ⟨g₀, hg₀⟩ := h_sph_ne
  have h_sph_nonneg := (abs_nonneg _).trans (le_csSup hSbdd_sph ⟨g₀, hg₀, rfl⟩)
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  rcases eq_or_ne f 0 with rfl | hf_ne
  · simpa using h_sph_nonneg
  · have hf_pos : 0 < ‖f‖ := dual_norm_pos hf_ne
    let g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_mem : g ∈ Metric.sphere (0 : StrongDual ℝ V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hf_pos.ne']
    have hf_eq : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']
    calc
      |A.supportFun f - B.supportFun f| = ‖f‖ * |A.supportFun g - B.supportFun g| := by
        conv_lhs =>
          rw [hf_eq, A.supportFun_smul_of_nonneg g hf_pos.le,
            B.supportFun_smul_of_nonneg g hf_pos.le, ← mul_sub, abs_mul, abs_of_nonneg hf_pos.le]
      _ ≤ sSup ((fun h : StrongDual ℝ V ↦ |A.supportFun h - B.supportFun h|) ''
          Metric.sphere 0 1) :=
        (mul_le_mul (mem_closedBall_zero_iff.mp hf) (le_csSup hSbdd_sph ⟨g, hg_mem, rfl⟩)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Exact Hausdorff distance between closed balls in any nontrivial real normed space:
$\mathrm{dist}(\overline{B}(x_0, r), \overline{B}(y_0, s)) = \|x_0 - y_0\| + |r - s|$. -/
theorem dist_closedBall [Nontrivial V] (x₀ y₀ : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (closedBall x₀ hr) (closedBall y₀ hs) = dist x₀ y₀ + |r - s| := by
  rw [dist_eq_sSup_sphere_abs_supportFun_sub]
  have h_sph_ne : (Metric.sphere (0 : StrongDual ℝ V) 1).Nonempty :=
    nonempty_sphere_dual_iff.mpr inferInstance
  have hSbdd := (bddAbove_closedBall_abs_supportFun_sub (closedBall x₀ hr) (closedBall y₀ hs)).mono
    (image_mono Metric.sphere_subset_closedBall)
  refine le_antisymm (csSup_le (h_sph_ne.image _) ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
    dsimp only
    rw [supportFun_closedBall, supportFun_closedBall, hf1,
      show f x₀ + r * 1 - (f y₀ + s * 1) = f (x₀ - y₀) + (r - s) by rw [map_sub]; ring]
    exact (abs_add_le _ _).trans (add_le_add ((Real.norm_eq_abs _).symm.trans_le
      ((f.le_opNorm (x₀ - y₀)).trans_eq (by rw [hf1, one_mul, dist_eq_norm]))) le_rfl)
  · obtain ⟨g, hg_norm, hg_val⟩ : ∃ g : StrongDual ℝ V, ‖g‖ = 1 ∧ g (x₀ - y₀) = ‖x₀ - y₀‖ := by
      rcases eq_or_ne (x₀ - y₀) 0 with hxy | hxy
      · obtain ⟨g, hg⟩ := h_sph_ne
        exact ⟨g, mem_sphere_zero_iff_norm.mp hg, by simp [hxy, _root_.map_zero]⟩
      · exact exists_dual_vector ℝ (x₀ - y₀) (norm_ne_zero_iff.mpr hxy)
    rcases le_total s r with hsr | hrs
    · have hg_mem : g ∈ Metric.sphere (0 : StrongDual ℝ V) 1 :=
        mem_sphere_zero_iff_norm.mpr hg_norm
      have hval : |(closedBall x₀ hr).supportFun g - (closedBall y₀ hs).supportFun g| =
          dist x₀ y₀ + |r - s| := by
        rw [supportFun_closedBall, supportFun_closedBall, hg_norm,
          show g x₀ + r * 1 - (g y₀ + s * 1) = g (x₀ - y₀) + (r - s) by rw [map_sub]; ring,
          hg_val, ← dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr hsr),
          abs_of_nonneg (add_nonneg dist_nonneg (sub_nonneg.mpr hsr))]
      exact hval ▸ le_csSup hSbdd ⟨g, hg_mem, rfl⟩
    · have hng_norm : ‖-g‖ = 1 := by rw [norm_neg, hg_norm]
      have hng_mem : -g ∈ Metric.sphere (0 : StrongDual ℝ V) 1 :=
        mem_sphere_zero_iff_norm.mpr hng_norm
      have hval : |(closedBall x₀ hr).supportFun (-g) - (closedBall y₀ hs).supportFun (-g)| =
          dist x₀ y₀ + |r - s| := by
        have h1 : (closedBall x₀ hr).supportFun (-g) - (closedBall y₀ hs).supportFun (-g) =
            -(dist x₀ y₀ + (s - r)) := by
          rw [supportFun_closedBall, supportFun_closedBall, hng_norm, neg_apply, neg_apply,
            show -g x₀ + r * 1 - (-g y₀ + s * 1) = -(g (x₀ - y₀) + (s - r)) by
              rw [map_sub]; ring,
            hg_val, ← dist_eq_norm]
        rw [h1, abs_neg, abs_of_nonneg (add_nonneg dist_nonneg (sub_nonneg.mpr hrs)),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact hval ▸ le_csSup hSbdd ⟨-g, hng_mem, rfl⟩

end HahnBanach

/-! ### Rådström Isometric Embedding on the Dual Closed Unit Ball and Operator Lift -/

section RadstromBall
section SeminormedBall
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity of `ClosedBoundedConvex.supportFun A` restricted to the dual closed unit ball. -/
theorem continuous_supportFun_closedBall (A : ClosedBoundedConvex V) :
    Continuous fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val := by
  have hlip : LipschitzWith ⟨normSet (A : Set V), normSet_nonneg A.nonempty A.isBounded⟩
      A.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact A.abs_supportFun_sub_le f g
  exact hlip.continuous.comp continuous_subtypeVal

/-- Uniform norm bound for `A.supportFun` on the dual closed unit ball. -/
theorem norm_supportFun_closedBall_le (A : ClosedBoundedConvex V)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    ‖A.supportFun f.val‖ ≤ normSet (A : Set V) := by
  rw [Real.norm_eq_abs]; exact abs_supportFun_le_of_norm_le_one A
      (mem_closedBall_zero_iff.mp f.property)

/-- **Rådström embedding** on the dual closed unit ball, sending `A` to `f ↦ A.supportFun f.1`
in `BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ`. -/
noncomputable def radstromEmbedding (A : ClosedBoundedConvex V) :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val)
    (continuous_supportFun_closedBall A) (normSet (A : Set V)) (norm_supportFun_closedBall_le A)

/-- Definitional unfolding of `ClosedBoundedConvex.radstromEmbedding`. -/
theorem radstromEmbedding_def (A : ClosedBoundedConvex V) :
    A.radstromEmbedding = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val)
      (continuous_supportFun_closedBall A)
      (normSet (A : Set V)) (norm_supportFun_closedBall_le A) := by rfl

/-- Evaluating `A.radstromEmbedding` at `f` in the dual closed unit ball yields
`A.supportFun f.1`. -/
@[simp, grind =]
theorem radstromEmbedding_apply (A : ClosedBoundedConvex V)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    A.radstromEmbedding f = A.supportFun f.val := by rfl

/-- `ClosedBoundedConvex.radstromEmbedding` is additive under closure-Minkowski addition. -/
@[simp, grind =]
theorem radstromEmbedding_add (A B : ClosedBoundedConvex V) :
    (A + B).radstromEmbedding = A.radstromEmbedding + B.radstromEmbedding := by ext f; simp

section T1Ball
variable [T1Space V]

/-- `ClosedBoundedConvex.radstromEmbedding` maps `0` (`{0}`) to `0`. -/
@[simp, grind =]
theorem radstromEmbedding_zero : (0 : ClosedBoundedConvex V).radstromEmbedding = 0 := by
  ext f; simp

/-- `ClosedBoundedConvex.radstromEmbedding` commutes with finite closure-Minkowski sums. -/
theorem radstromEmbedding_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ClosedBoundedConvex V) :
    (∑ i ∈ s, F i).radstromEmbedding = ∑ i ∈ s, (F i).radstromEmbedding := by
  ext f; simp [supportFun_finset_sum]

/-- `ClosedBoundedConvex.radstromEmbedding` commutes with nonnegative real scalar dilation. -/
theorem radstromEmbedding_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : ClosedBoundedConvex V) :
    (c • A).radstromEmbedding = c • A.radstromEmbedding := by
  ext f; simp [supportFun_smul_eq_mul_of_nonneg hc]

/-- `ClosedBoundedConvex.radstromEmbedding` is `ℝ≥0`-linear. -/
theorem radstromEmbedding_smul_nnreal (c : ℝ≥0) (A : ClosedBoundedConvex V) :
    (c • A).radstromEmbedding = c • A.radstromEmbedding :=
  radstromEmbedding_smul_of_nonneg c.coe_nonneg A

end T1Ball
end SeminormedBall

section NormedBall
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Rådström's isometric embedding theorem** for `ClosedBoundedConvex V` (unconditional for all
real normed spaces `V`, trivial or nontrivial, finite- or infinite-dimensional). -/
theorem isometry_radstromEmbedding : Isometry (radstromEmbedding (V := V)) :=
  Isometry.of_dist_eq fun A B ↦ by
    rw [BoundedContinuousFunction.dist_eq_iSup, dist_eq_sSup_closedBall_abs_supportFun_sub,
      sSup_image']
    exact iSup_congr fun f ↦ Real.dist_eq _ _

/-- `ClosedBoundedConvex.radstromEmbedding` is injective on `ClosedBoundedConvex V`. -/
theorem radstromEmbedding_injective : Function.Injective (radstromEmbedding (V := V)) :=
  isometry_radstromEmbedding.injective

/-- Distance between Rådström images equals the Hausdorff distance. -/
@[simp, grind =]
theorem dist_radstromEmbedding (A B : ClosedBoundedConvex V) :
    dist A.radstromEmbedding B.radstromEmbedding = dist A B :=
  isometry_radstromEmbedding.dist_eq A B

/-- The Banach-space norm of `A.radstromEmbedding - B.radstromEmbedding` equals `dist A B`. -/
@[simp, grind =]
theorem norm_radstromEmbedding_sub (A B : ClosedBoundedConvex V) :
    ‖A.radstromEmbedding - B.radstromEmbedding‖ = dist A B := by
  rw [← dist_eq_norm, dist_radstromEmbedding]

/-- The supremum norm of `A.radstromEmbedding` equals `normSet (A : Set V)`. -/
@[simp, grind =]
theorem norm_radstromEmbedding_eq_normSet (A : ClosedBoundedConvex V) :
    ‖A.radstromEmbedding‖ = normSet (A : Set V) := by
  refine le_antisymm
    ((BoundedContinuousFunction.norm_le (normSet_nonneg A.nonempty A.isBounded)).mpr
      (norm_supportFun_closedBall_le A)) ?_
  rw [normSet_le_iff A.nonempty A.isBounded]; intro x hx
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector'' ℝ x
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := mem_closedBall_zero_iff.mpr hf_norm
  have hx_le : ‖x‖ ≤ A.supportFun f := by simpa [hf_val] using A.apply_le_supportFun f hx
  have hf_nonneg : 0 ≤ A.supportFun f := (norm_nonneg x).trans hx_le
  exact hx_le.trans ((by rw [radstromEmbedding_apply, Real.norm_of_nonneg hf_nonneg] :
    A.supportFun f = ‖A.radstromEmbedding ⟨f, hf_mem⟩‖).trans_le
    (BoundedContinuousFunction.norm_coe_le_norm A.radstromEmbedding ⟨f, hf_mem⟩))

private lemma continuous_eval_closedBall (v : V) :
    Continuous fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ f.val v :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp continuous_subtypeVal

private lemma norm_eval_closedBall_le (v : V) (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    ‖f.val v‖ ≤ ‖v‖ :=
  (f.val.le_opNorm v).trans ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp f.property)
    (norm_nonneg v)).trans_eq (one_mul _))

private noncomputable def singletonRadstromLM :
    V →ₗ[ℝ] BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ where
  toFun v := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ f.val v)
    (continuous_eval_closedBall v) ‖v‖ (norm_eval_closedBall_le v)
  map_add' u v := by ext f; exact _root_.map_add f.val u v
  map_smul' c v := by ext f; exact _root_.map_smul f.val c v

/-- Canonical evaluation linear isometry $V \hookrightarrow C_{\mathrm{b}}(B_{V^*}, \mathbb{R})$
sending $v \in V$ to $f \mapsto f(v)$ on the dual closed unit ball. -/
noncomputable def singletonRadstromLI :
    V →ₗᵢ[ℝ] BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ where
  toLinearMap := singletonRadstromLM
  norm_map' v := by
    have heq : singletonRadstromLM v = (singleton v).radstromEmbedding := by
      ext f; simp [singletonRadstromLM]
    rw [heq, norm_radstromEmbedding_eq_normSet, normSet_def, coe_singleton, image_singleton,
      csSup_singleton]

/-- Evaluating `singletonRadstromLI v` at `f` yields `f.1 v`. -/
@[simp, grind =]
theorem singletonRadstromLI_apply (v : V) (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    singletonRadstromLI v f = f.val v := by rfl

/-- `radstromEmbedding` restricted to singletons coincides with `singletonRadstromLI`. -/
theorem radstromEmbedding_singleton (v : V) :
    (singleton v).radstromEmbedding = singletonRadstromLI v := by ext f; simp

/-- The Rådström norm of a singleton `{v}` equals `‖v‖`. -/
theorem norm_radstromEmbedding_singleton (v : V) : ‖(singleton v).radstromEmbedding‖ = ‖v‖ := by
  rw [radstromEmbedding_singleton, LinearIsometry.norm_map]

/-- `ClosedBoundedConvex.radstromEmbedding` is an order embedding:
$A \le B \iff \Phi(A) \le \Phi(B)$. -/
theorem le_iff_radstromEmbedding_le {A B : ClosedBoundedConvex V} :
    A ≤ B ↔ A.radstromEmbedding ≤ B.radstromEmbedding := by
  rw [le_iff_forall_supportFun_le]
  refine ⟨fun h f ↦ h f.val, fun h f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hf_pos : 0 < ‖f‖ := dual_norm_pos hf
    set g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hf_pos.ne']
    rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne'],
      A.supportFun_smul_of_nonneg g hf_pos.le, B.supportFun_smul_of_nonneg g hf_pos.le]
    exact mul_le_mul_of_nonneg_left (h ⟨g, hg_mem⟩) hf_pos.le

/-- When `V` is complete, `radstromEmbedding` is a closed topological embedding. -/
theorem isClosedEmbedding_radstromEmbedding [CompleteSpace V] :
    Topology.IsClosedEmbedding (radstromEmbedding (V := V)) :=
  isometry_radstromEmbedding.isClosedEmbedding

/-- When `V` is complete, the range of `radstromEmbedding` is closed in
`BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ`. -/
theorem isClosed_range_radstromEmbedding [CompleteSpace V] :
    IsClosed (Set.range (radstromEmbedding (V := V))) :=
  isClosedEmbedding_radstromEmbedding.isClosed_range

end NormedBall

section RadstromMapLift
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- For $T \in \mathcal{L}(V, W)$ and $g$ in the dual unit ball, $\|T\|^{-1} (g \circ T)$ lies in
the dual unit ball of $V$. -/
theorem mem_closedBall_inv_norm_smul_comp (T : V →L[ℝ] W)
    (g : Metric.closedBall (0 : StrongDual ℝ W) 1) :
    ‖T‖⁻¹ • (g.val.comp T) ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne ‖T‖ 0 with hT | hT
  · simp [hT]
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le), inv_mul_le_iff₀ hT_pos,
      mul_one]
    exact (g.val.opNorm_comp_le T).trans ((mul_le_mul_of_nonneg_right
      (mem_closedBall_zero_iff.mp g.property) (norm_nonneg T)).trans_eq (one_mul _))

private noncomputable def dualBallPullback (T : V →L[ℝ] W)
    (g : Metric.closedBall (0 : StrongDual ℝ W) 1) :
    Metric.closedBall (0 : StrongDual ℝ V) 1 :=
  ⟨‖T‖⁻¹ • (g.val.comp T), mem_closedBall_inv_norm_smul_comp T g⟩

private lemma continuous_dualBallPullback (T : V →L[ℝ] W) : Continuous (dualBallPullback T) := by
  refine Continuous.subtype_mk ?_ _
  have hcomp_lip : LipschitzWith ‖T‖₊ (fun f : StrongDual ℝ W ↦ f.comp T) :=
    LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, coe_nnNorm,
        show f₁.comp T - f₂.comp T = (f₁ - f₂).comp T by ext x; simp, mul_comm]
      exact (f₁ - f₂).opNorm_comp_le T
  exact (hcomp_lip.continuous.comp continuous_subtypeVal).const_smul ‖T‖⁻¹

private lemma norm_radstromMapFun_le (T : V →L[ℝ] W)
    (φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ)
    (g : Metric.closedBall (0 : StrongDual ℝ W) 1) :
    ‖‖T‖ * φ (dualBallPullback T g)‖ ≤ ‖T‖ * ‖φ‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg T)]
  exact mul_le_mul_of_nonneg_left
    (BoundedContinuousFunction.norm_coe_le_norm φ (dualBallPullback T g)) (norm_nonneg T)

private noncomputable def radstromMapLM (T : V →L[ℝ] W) :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ →ₗ[ℝ]
      BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ W) 1) ℝ where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g ↦ ‖T‖ * φ (dualBallPullback T g))
    (continuous_const.mul (φ.continuous.comp (continuous_dualBallPullback T))) (‖T‖ * ‖φ‖)
    (norm_radstromMapFun_le T φ)
  map_add' φ ψ := by ext g; exact mul_add ‖T‖ (φ _) (ψ _)
  map_smul' c φ := by ext g; change ‖T‖ * (c * φ _) = c * (‖T‖ * φ _); ring

/-- Continuous linear operator lift $T_* \colon C_{\mathrm{b}}(B_{V^*}, \mathbb{R}) \to_L
C_{\mathrm{b}}(B_{W^*}, \mathbb{R})$ of `ClosedBoundedConvex.map T`, defined by
$(T_* \varphi)(g) = \|T\| \, \varphi(\|T\|^{-1} (g \circ T))$. -/
noncomputable def radstromMapL (T : V →L[ℝ] W) :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ →L[ℝ]
      BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ W) 1) ℝ :=
  (radstromMapLM T).mkContinuous ‖T‖ fun φ ↦
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg T) (norm_nonneg φ))).mpr
      (norm_radstromMapFun_le T φ)

/-- Pointwise evaluation of `ClosedBoundedConvex.radstromMapL`. -/
@[simp, grind =]
theorem radstromMapL_apply (T : V →L[ℝ] W)
    (φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ)
    (g : Metric.closedBall (0 : StrongDual ℝ W) 1) :
    radstromMapL T φ g =
      ‖T‖ * φ ⟨‖T‖⁻¹ • (g.val.comp T), mem_closedBall_inv_norm_smul_comp T g⟩ := by rfl

/-- `radstromMapL T` intertwines `radstromEmbedding` with `ClosedBoundedConvex.map T` for every
`T : V →L[ℝ] W` and `A : ClosedBoundedConvex V`. -/
@[simp, grind =]
theorem radstromMapL_radstromEmbedding (T : V →L[ℝ] W) (A : ClosedBoundedConvex V) :
    radstromMapL T A.radstromEmbedding = (A.map T).radstromEmbedding := by
  ext g
  rw [radstromMapL_apply, radstromEmbedding_apply, radstromEmbedding_apply, supportFun_map]
  rcases eq_or_ne ‖T‖ 0 with hT | hT
  · have hcomp_norm : ‖g.val.comp T‖ = 0 :=
      le_antisymm ((g.val.opNorm_comp_le T).trans (by simp [hT])) (norm_nonneg _)
    simp [hT, dual_norm_eq_zero_iff.mp hcomp_norm]
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    rw [A.supportFun_smul_of_nonneg _ (inv_nonneg.mpr hT_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hT, one_mul]

/-- `radstromMapL` of the zero continuous linear map is `0`. -/
@[simp]
theorem radstromMapL_zero : radstromMapL (0 : V →L[ℝ] W) = 0 := by ext φ g; simp

/-- The operator norm of `radstromMapL T` is bounded above by `‖T‖`. -/
theorem norm_radstromMapL_le (T : V →L[ℝ] W) : ‖radstromMapL T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

end RadstromMapLift

section NormRadstromMapL
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On real normed spaces, the operator norm of `radstromMapL T` equals `‖T‖` identically. -/
@[simp, grind =]
theorem norm_radstromMapL (T : V →L[ℝ] W) : ‖radstromMapL T‖ = ‖T‖ := by
  refine le_antisymm (norm_radstromMapL_le T)
    (T.opNorm_le_bound (norm_nonneg (radstromMapL T)) fun v ↦ ?_)
  calc
    ‖T v‖ = ‖radstromMapL T (singleton v).radstromEmbedding‖ := by
      rw [← norm_radstromEmbedding_singleton (T v), ← map_singleton,
        radstromMapL_radstromEmbedding]
    _ ≤ ‖radstromMapL T‖ * ‖v‖ :=
      ((radstromMapL T).le_opNorm _).trans_eq (by rw [norm_radstromEmbedding_singleton])

end NormRadstromMapL
end RadstromBall

/-! ### Dual Unit-Sphere Rådström Embedding, Restriction, and Homogeneous Extension -/

section RadstromSphere
section SeminormedSphere
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity of `A.supportFun` restricted to the dual unit sphere. -/
theorem continuous_supportFun_sphere (A : ClosedBoundedConvex V) :
    Continuous fun f : Metric.sphere (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val :=
  (continuous_supportFun_closedBall A).comp
    (continuous_subtypeVal.subtype_mk fun f ↦ Metric.sphere_subset_closedBall f.property)

/-- Uniform norm bound for `A.supportFun` on the dual unit sphere. -/
theorem norm_supportFun_sphere_le (A : ClosedBoundedConvex V)
    (f : Metric.sphere (0 : StrongDual ℝ V) 1) :
    ‖A.supportFun f.val‖ ≤ normSet (A : Set V) :=
  norm_supportFun_closedBall_le A ⟨f.val, Metric.sphere_subset_closedBall f.property⟩

/-- **Dual unit-sphere Rådström embedding**, sending `A` to the restriction of `A.supportFun`
to `Metric.sphere (0 : StrongDual ℝ V) 1`. -/
noncomputable def sphereRadstromEmbedding (A : ClosedBoundedConvex V) :
    BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f : Metric.sphere (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val)
    (continuous_supportFun_sphere A) (normSet (A : Set V)) (norm_supportFun_sphere_le A)

/-- Definitional unfolding of `ClosedBoundedConvex.sphereRadstromEmbedding`. -/
theorem sphereRadstromEmbedding_def (A : ClosedBoundedConvex V) :
    A.sphereRadstromEmbedding = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun f : Metric.sphere (0 : StrongDual ℝ V) 1 ↦ A.supportFun f.val)
      (continuous_supportFun_sphere A)
      (normSet (A : Set V)) (norm_supportFun_sphere_le A) := by rfl

/-- Evaluating `A.sphereRadstromEmbedding` at `f` on the dual unit sphere yields
`A.supportFun f.1`. -/
@[simp, grind =]
theorem sphereRadstromEmbedding_apply (A : ClosedBoundedConvex V)
    (f : Metric.sphere (0 : StrongDual ℝ V) 1) :
    A.sphereRadstromEmbedding f = A.supportFun f.val := by rfl

private noncomputable def radstromToSphereLM :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ →ₗ[ℝ]
      BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ where
  toFun φ := φ.compContinuous (ContinuousMap.mk
    (fun f ↦ ⟨f.val, Metric.sphere_subset_closedBall f.property⟩)
        (continuous_subtypeVal.subtype_mk _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_radstromToSphereLM_le
    (φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ) :
    ‖radstromToSphereLM φ‖ ≤ 1 * ‖φ‖ := by
  rw [one_mul]; exact (BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun f ↦
    BoundedContinuousFunction.norm_coe_le_norm φ ⟨f.val, Metric.sphere_subset_closedBall f.property⟩

/-- Continuous linear restriction from `Metric.closedBall (0 : StrongDual ℝ V) 1` to
`Metric.sphere (0 : StrongDual ℝ V) 1`. -/
noncomputable def radstromToSphereL :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ →L[ℝ]
      BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ :=
  radstromToSphereLM.mkContinuous 1 norm_radstromToSphereLM_le

/-- Pointwise evaluation of `radstromToSphereL`. -/
@[simp, grind =]
theorem radstromToSphereL_apply
    (φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ)
    (f : Metric.sphere (0 : StrongDual ℝ V) 1) :
    radstromToSphereL φ f = φ ⟨f.val, Metric.sphere_subset_closedBall f.property⟩ := by rfl

/-- Restricting `A.radstromEmbedding` to the dual unit sphere yields `A.sphereRadstromEmbedding`. -/
@[simp, grind =]
theorem radstromToSphereL_radstromEmbedding (A : ClosedBoundedConvex V) :
    radstromToSphereL A.radstromEmbedding = A.sphereRadstromEmbedding := by ext f; rfl

/-- The operator norm of `radstromToSphereL` is at most `1`. -/
theorem norm_radstromToSphereL_le : ‖radstromToSphereL (V := V)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le radstromToSphereLM zero_le_one norm_radstromToSphereLM_le

/-- For $f \in V^* \setminus \{0\}$, $\|f\|^{-1} f$ lies on the dual unit sphere $S_{V^*}$. -/
theorem mem_sphere_inv_norm_smul {f : StrongDual ℝ V} (hf : f ≠ 0) :
    ‖f‖⁻¹ • f ∈ Metric.sphere (0 : StrongDual ℝ V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (dual_norm_eq_zero_iff.not.mpr hf)]

private noncomputable def sphereToRadstromFun
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) : ℝ := by
  classical exact if hf : f.val =
      0 then 0 else ‖f.val‖ * ψ ⟨‖f.val‖⁻¹ • f.val, mem_sphere_inv_norm_smul hf⟩

private lemma sphereToRadstromFun_of_eq_zero
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ)
    {f : Metric.closedBall (0 : StrongDual ℝ V) 1} (hf : f.val = 0) :
    sphereToRadstromFun ψ f = 0 := by simp [sphereToRadstromFun, hf]

private lemma sphereToRadstromFun_of_ne_zero
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ)
    {f : Metric.closedBall (0 : StrongDual ℝ V) 1} (hf : f.val ≠ 0) :
    sphereToRadstromFun ψ f = ‖f.val‖ * ψ ⟨‖f.val‖⁻¹ • f.val, mem_sphere_inv_norm_smul hf⟩ := by
  simp [sphereToRadstromFun, hf]

private lemma abs_sphereToRadstromFun_le
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    |sphereToRadstromFun ψ f| ≤ ‖f.val‖ * ‖ψ‖ := by
  rcases eq_or_ne f.val 0 with hf | hf
  · simp [sphereToRadstromFun_of_eq_zero ψ hf, hf]
  · rw [sphereToRadstromFun_of_ne_zero ψ hf, abs_mul, abs_of_nonneg (norm_nonneg f.val)]
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.norm_coe_le_norm ψ _) (norm_nonneg f.val)

private lemma continuous_sphereToRadstromFun
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ) :
    Continuous (sphereToRadstromFun ψ) := by
  rw [continuous_iff_continuousAt]; intro f₀
  rcases eq_or_ne f₀.val 0 with hf₀ | hf₀
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (‖ψ‖ + 1), div_pos hε (by positivity), fun f hf ↦ ?_⟩
    have hfnorm : ‖f.val‖ < ε / (‖ψ‖ + 1) := by simpa [Subtype.dist_eq, dist_eq_norm, hf₀] using hf
    rw [Real.dist_eq, sphereToRadstromFun_of_eq_zero ψ hf₀, sub_zero]
    exact ((abs_sphereToRadstromFun_le ψ f).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hfnorm (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  · let U : Set (Metric.closedBall (0 : StrongDual ℝ V) 1) := {f | f.val ≠ 0}
    have hU_open : IsOpen U := isOpen_compl_singleton.preimage continuous_subtypeVal
    have h_proj_cont :
        ContinuousOn (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ ‖f.val‖⁻¹ • f.val) U :=
      ((continuous_subtypeVal.norm.continuousOn).inv₀
        fun _ hf ↦ dual_norm_eq_zero_iff.not.mpr hf).smul continuous_subtypeVal.continuousOn
    let gU : U → Metric.sphere (0 : StrongDual ℝ V) 1 :=
      fun f ↦ ⟨‖f.val.val‖⁻¹ • f.val.val, mem_sphere_inv_norm_smul f.property⟩
    have hgU_cont : Continuous gU :=
      Continuous.subtype_mk (h_proj_cont.comp_continuous continuous_subtypeVal fun f ↦ f.property) _
    have h_on : ContinuousOn (sphereToRadstromFun ψ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict (sphereToRadstromFun ψ) = fun f : U ↦ ‖f.val.val‖ * ψ (gU f) := by
        ext f; exact sphereToRadstromFun_of_ne_zero ψ f.property
      rw [heq]; exact (continuous_subtypeVal.comp continuous_subtypeVal).norm.mul
        (ψ.continuous.comp hgU_cont)
    exact h_on.continuousAt (hU_open.mem_nhds hf₀)

private noncomputable def sphereToRadstromLM :
    BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ →ₗ[ℝ]
      BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ where
  toFun ψ := BoundedContinuousFunction.ofNormedAddCommGroup
    (sphereToRadstromFun ψ) (continuous_sphereToRadstromFun ψ) ‖ψ‖ fun f ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sphereToRadstromFun_le ψ f).trans
        (mul_le_of_le_one_left (norm_nonneg ψ) (mem_closedBall_zero_iff.mp f.property))
  map_add' ψ₁ ψ₂ := by
    ext f
    change sphereToRadstromFun (ψ₁ + ψ₂) f = sphereToRadstromFun ψ₁ f + sphereToRadstromFun ψ₂ f
    rcases eq_or_ne f.val 0 with hf | hf <;>
      simp [sphereToRadstromFun_of_eq_zero, sphereToRadstromFun_of_ne_zero, hf, mul_add]
  map_smul' c ψ := by
    ext f; change sphereToRadstromFun (c • ψ) f = c * sphereToRadstromFun ψ f
    rcases eq_or_ne f.val 0 with hf | hf <;>
      simp [sphereToRadstromFun_of_eq_zero, sphereToRadstromFun_of_ne_zero, hf, mul_left_comm]

private lemma radstromToSphereL_sphereToRadstromLM
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ) :
    radstromToSphereL (sphereToRadstromLM ψ) = ψ := by
  ext g
  have hg1 : ‖g.val‖ = 1 := mem_sphere_zero_iff_norm.mp g.property
  have hg_ne : g.val ≠ 0 := fun h0 ↦ by simp [h0] at hg1
  have hsub : (⟨‖g.val‖⁻¹ • g.val, mem_sphere_inv_norm_smul hg_ne⟩ :
      Metric.sphere (0 : StrongDual ℝ V) 1) = g := by ext; simp [hg1]
  change sphereToRadstromFun ψ ⟨g.val, Metric.sphere_subset_closedBall g.property⟩ = ψ g
  rw [sphereToRadstromFun_of_ne_zero ψ hg_ne, hsub, hg1, one_mul]

/-- Positive $1$-homogeneous linear isometric extension from
`BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ` to
`BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ`. -/
noncomputable def sphereToRadstromLI :
    BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ →ₗᵢ[ℝ]
      BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ where
  toLinearMap := sphereToRadstromLM
  norm_map' ψ := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg ψ)).mpr fun f ↦ ?_) ?_
    · change ‖sphereToRadstromFun ψ f‖ ≤ ‖ψ‖; rw [Real.norm_eq_abs]
      exact (abs_sphereToRadstromFun_le ψ f).trans
        (mul_le_of_le_one_left (norm_nonneg ψ) (mem_closedBall_zero_iff.mp f.property))
    · calc
        ‖ψ‖ = ‖radstromToSphereL (sphereToRadstromLM ψ)‖ := by
          rw [radstromToSphereL_sphereToRadstromLM]
        _ ≤ ‖sphereToRadstromLM ψ‖ := (radstromToSphereL.le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right norm_radstromToSphereL_le (norm_nonneg _)).trans_eq
            (one_mul _))

/-- Evaluation of `sphereToRadstromLI ψ` at the zero functional in the dual closed unit ball. -/
@[simp, grind =]
theorem sphereToRadstromLI_apply_zero
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ) :
    sphereToRadstromLI ψ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = 0 :=
  sphereToRadstromFun_of_eq_zero ψ rfl

/-- Evaluation of `sphereToRadstromLI ψ` at a nonzero functional `f` in the dual closed unit
ball. -/
theorem sphereToRadstromLI_apply_of_ne_zero
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ)
    {f : Metric.closedBall (0 : StrongDual ℝ V) 1} (hf : f.val ≠ 0) :
    sphereToRadstromLI ψ f = ‖f.val‖ * ψ ⟨‖f.val‖⁻¹ • f.val, mem_sphere_inv_norm_smul hf⟩ :=
  sphereToRadstromFun_of_ne_zero ψ hf

/-- `radstromToSphereL` is a left inverse to `sphereToRadstromLI`. -/
@[simp, grind =]
theorem radstromToSphereL_sphereToRadstromLI
    (ψ : BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ V) 1) ℝ) :
    radstromToSphereL (sphereToRadstromLI ψ) = ψ :=
  radstromToSphereL_sphereToRadstromLM ψ

/-- Extending `A.sphereRadstromEmbedding` $1$-homogeneously recovers `A.radstromEmbedding`. -/
@[simp, grind =]
theorem sphereToRadstromLI_sphereRadstromEmbedding (A : ClosedBoundedConvex V) :
    sphereToRadstromLI A.sphereRadstromEmbedding = A.radstromEmbedding := by
  ext f; rcases eq_or_ne f.val 0 with hf | hf
  · rw [show f = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ from Subtype.ext hf]; simp
  · have hf_pos : 0 < ‖f.val‖ := dual_norm_pos hf
    rw [sphereToRadstromLI_apply_of_ne_zero _ hf, radstromEmbedding_apply,
      sphereRadstromEmbedding_apply, A.supportFun_smul_of_nonneg _ (inv_nonneg.mpr hf_pos.le),
      ← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul]

/-- On `Submodule.span ℝ (Set.range radstromEmbedding)`, `sphereToRadstromLI ∘ radstromToSphereL`
is the identity. -/
theorem sphereToRadstromLI_radstromToSphereL_of_mem_span
    {φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ}
    (hφ : φ ∈ Submodule.span ℝ (Set.range (radstromEmbedding (V := V)))) :
    sphereToRadstromLI (radstromToSphereL φ) = φ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨A, rfl⟩
    rw [radstromToSphereL_radstromEmbedding, sphereToRadstromLI_sphereRadstromEmbedding]
  · simp
  · intro x y _ _ hx hy; rw [_root_.map_add, _root_.map_add, hx, hy]
  · intro c x _ hx; rw [_root_.map_smul, _root_.map_smul, hx]

/-- On `Submodule.span ℝ (Set.range radstromEmbedding)`, `radstromToSphereL` is norm-preserving. -/
theorem norm_radstromToSphereL_of_mem_span
    {φ : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ}
    (hφ : φ ∈ Submodule.span ℝ (Set.range (radstromEmbedding (V := V)))) :
    ‖radstromToSphereL φ‖ = ‖φ‖ := by
  rw [← LinearIsometry.norm_map sphereToRadstromLI,
    sphereToRadstromLI_radstromToSphereL_of_mem_span hφ]

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` is additive under closure-Minkowski addition. -/
@[simp, grind =]
theorem sphereRadstromEmbedding_add (A B : ClosedBoundedConvex V) :
    (A + B).sphereRadstromEmbedding = A.sphereRadstromEmbedding + B.sphereRadstromEmbedding := by
  ext f; simp

section T1Sphere
variable [T1Space V]

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` maps `0` (`{0}`) to `0`. -/
@[simp, grind =]
theorem sphereRadstromEmbedding_zero :
    (0 : ClosedBoundedConvex V).sphereRadstromEmbedding = 0 := by ext f; simp

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` commutes with finite closure-Minkowski sums. -/
theorem sphereRadstromEmbedding_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ClosedBoundedConvex V) :
    (∑ i ∈ s, F i).sphereRadstromEmbedding = ∑ i ∈ s, (F i).sphereRadstromEmbedding := by
  ext f; simp [supportFun_finset_sum]

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` commutes with nonnegative real scalar dilation. -/
theorem sphereRadstromEmbedding_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : ClosedBoundedConvex V) :
    (c • A).sphereRadstromEmbedding = c • A.sphereRadstromEmbedding := by
  ext f; simp [supportFun_smul_eq_mul_of_nonneg hc]

end T1Sphere
end SeminormedSphere

section NormedSphere
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- When `V` is nontrivial, the restriction operator `radstromToSphereL` has operator norm `1`. -/
@[simp, grind =]
theorem norm_radstromToSphereL [Nontrivial V] : ‖radstromToSphereL (V := V)‖ = 1 := by
  refine le_antisymm norm_radstromToSphereL_le ?_
  obtain ⟨g, hg⟩ := nonempty_sphere_dual_iff.mpr (inferInstance : Nontrivial V)
  let one_ball : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ :=
    BoundedContinuousFunction.const _ 1
  have hone_le : ‖one_ball‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp [one_ball]
  calc
    (1 : ℝ) = ‖radstromToSphereL one_ball ⟨g, hg⟩‖ := by simp [one_ball]
    _ ≤ ‖radstromToSphereL one_ball‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖radstromToSphereL (V := V)‖ * ‖one_ball‖ := radstromToSphereL.le_opNorm one_ball
    _ ≤ ‖radstromToSphereL (V := V)‖ :=
      (mul_le_mul_of_nonneg_left hone_le (norm_nonneg (radstromToSphereL (V := V)))).trans_eq
        (mul_one _)

/-- **Dual unit-sphere Rådström isometry**: `sphereRadstromEmbedding` is an isometry from
`ClosedBoundedConvex V` into bounded continuous functions on the dual unit sphere. -/
theorem isometry_sphereRadstromEmbedding : Isometry (sphereRadstromEmbedding (V := V)) :=
  Isometry.of_dist_eq fun A B ↦ by
    rw [← sphereToRadstromLI.isometry.dist_eq, sphereToRadstromLI_sphereRadstromEmbedding,
      sphereToRadstromLI_sphereRadstromEmbedding, dist_radstromEmbedding]

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` is injective. -/
theorem sphereRadstromEmbedding_injective :
    Function.Injective (sphereRadstromEmbedding (V := V)) :=
  isometry_sphereRadstromEmbedding.injective

/-- Distance between dual unit-sphere Rådström images equals the Hausdorff distance. -/
@[simp, grind =]
theorem dist_sphereRadstromEmbedding (A B : ClosedBoundedConvex V) :
    dist A.sphereRadstromEmbedding B.sphereRadstromEmbedding = dist A B :=
  isometry_sphereRadstromEmbedding.dist_eq A B

/-- The norm of `A.sphereRadstromEmbedding - B.sphereRadstromEmbedding` equals `dist A B`. -/
@[simp, grind =]
theorem norm_sphereRadstromEmbedding_sub (A B : ClosedBoundedConvex V) :
    ‖A.sphereRadstromEmbedding - B.sphereRadstromEmbedding‖ = dist A B := by
  rw [← dist_eq_norm, dist_sphereRadstromEmbedding]

/-- The norm of `A.sphereRadstromEmbedding` equals `normSet (A : Set V)`. -/
@[simp, grind =]
theorem norm_sphereRadstromEmbedding_eq_normSet (A : ClosedBoundedConvex V) :
    ‖A.sphereRadstromEmbedding‖ = normSet (A : Set V) := by
  rw [← LinearIsometry.norm_map sphereToRadstromLI, sphereToRadstromLI_sphereRadstromEmbedding,
    norm_radstromEmbedding_eq_normSet]

/-- `ClosedBoundedConvex.sphereRadstromEmbedding` is an order embedding. -/
theorem le_iff_sphereRadstromEmbedding_le {A B : ClosedBoundedConvex V} :
    A ≤ B ↔ A.sphereRadstromEmbedding ≤ B.sphereRadstromEmbedding := by
  rw [le_iff_radstromEmbedding_le]
  refine ⟨fun h g ↦ h ⟨g.val, Metric.sphere_subset_closedBall g.property⟩, fun h f ↦ ?_⟩
  rcases eq_or_ne f.val 0 with hf | hf
  · rw [show f = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ from Subtype.ext hf]; simp
  · have hf_pos : 0 < ‖f.val‖ := dual_norm_pos hf
    let g : Metric.sphere (0 : StrongDual ℝ V) 1 :=
      ⟨‖f.val‖⁻¹ • f.val, mem_sphere_inv_norm_smul hf⟩
    have hf_eq : f.val = ‖f.val‖ • g.val := by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']
    change A.supportFun f.val ≤ B.supportFun f.val
    rw [hf_eq, A.supportFun_smul_of_nonneg g.val hf_pos.le,
      B.supportFun_smul_of_nonneg g.val hf_pos.le]
    exact mul_le_mul_of_nonneg_left (h g) hf_pos.le

/-- When `V` is complete, the range of `sphereRadstromEmbedding` is closed. -/
theorem isClosed_range_sphereRadstromEmbedding [CompleteSpace V] :
    IsClosed (Set.range (sphereRadstromEmbedding (V := V))) :=
  isometry_sphereRadstromEmbedding.isClosedEmbedding.isClosed_range

end NormedSphere
end RadstromSphere
end ClosedBoundedConvex

/-! ### Compatibility with `ConvexBody.toClosedBoundedConvex` -/

namespace ConvexBody
variable {V W : Type*}

/-- `ConvexBody.toClosedBoundedConvex` preserves support functions identically. -/
@[simp, grind =]
theorem supportFun_toClosedBoundedConvex [SeminormedAddCommGroup V] [NormedSpace ℝ V] [T2Space V]
    (K : ConvexBody V) (f : StrongDual ℝ V) :
    K.toClosedBoundedConvex.supportFun f = K.supportFun f := by
  rw [ClosedBoundedConvex.supportFun_def, ConvexBody.supportFun_def, coe_toClosedBoundedConvex]

/-- `ConvexBody.toClosedBoundedConvex` intertwines `ConvexBody.map` with
`ClosedBoundedConvex.map`. -/
@[simp]
theorem toClosedBoundedConvex_map [SeminormedAddCommGroup V] [NormedSpace ℝ V] [T2Space V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] [T2Space W]
    (T : V →L[ℝ] W) (K : ConvexBody V) :
    (K.map T).toClosedBoundedConvex = K.toClosedBoundedConvex.map T := by
  refine ClosedBoundedConvex.ext ?_
  rw [coe_toClosedBoundedConvex, ClosedBoundedConvex.coe_map, coe_toClosedBoundedConvex,
    coe_map]
  exact (K.isCompact.image T.continuous).isClosed.closure_eq.symm

/-- `ConvexBody.toClosedBoundedConvex` intertwines `ClosedBoundedConvex.radstromEmbedding` with
`ConvexBody.radstromEmbedding`. -/
@[simp, grind =]
theorem radstromEmbedding_toClosedBoundedConvex [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ConvexBody V) :
    K.toClosedBoundedConvex.radstromEmbedding = K.radstromEmbedding := by
  ext f
  rw [ClosedBoundedConvex.radstromEmbedding_apply, ConvexBody.radstromEmbedding_apply,
    supportFun_toClosedBoundedConvex]

end ConvexBody

/-! ### Non-Vacuity, Boundary Degeneracy, and Concrete Witnesses -/

namespace ClosedBoundedConvex
section Witnesses

/-- On the trivial space `PUnit`, the dual unit sphere is empty. -/
theorem sphere_dual_punit_eq_empty : Metric.sphere (0 : StrongDual ℝ PUnit) 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro f hf
  have hf0 : f = 0 := Subsingleton.elim f 0
  have hf1 : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  simp [hf0] at hf1

/-- On `PUnit`, the dual closed unit ball is nonempty (`{0}`). -/
theorem nonempty_closedBall_dual_punit :
    (Metric.closedBall (0 : StrongDual ℝ PUnit) 1).Nonempty :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- On `PUnit`, `radstromToSphereL` collapses to `0` with operator norm `0`. -/
theorem norm_radstromToSphereL_punit : ‖radstromToSphereL (V := PUnit)‖ = 0 := by
  have hzero : radstromToSphereL (V := PUnit) = 0 := by
    ext φ f; exact False.elim (by simpa [sphere_dual_punit_eq_empty] using f.property)
  rw [hzero]; exact ContinuousLinearMap.opNorm_zero

/-- On `PUnit`, `radstromToSphereL` is not injective on `C_b(B_{V^*}, ℝ)`. -/
theorem not_injective_radstromToSphereL_punit :
    ¬ Function.Injective (radstromToSphereL (V := PUnit)) := by
  intro hinj
  let c0 : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ PUnit) 1) ℝ := 0
  let c1 : BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ PUnit) 1) ℝ :=
    BoundedContinuousFunction.const _ 1
  have heq : radstromToSphereL c0 = radstromToSphereL c1 := by
    ext f; exact False.elim (by simpa [sphere_dual_punit_eq_empty] using f.property)
  have hval := congrArg (fun φ ↦ φ ⟨0, Metric.mem_closedBall_self zero_le_one⟩) (hinj heq)
  norm_num [c0, c1] at hval

/-- The unit interval $[0, 1] \subset \mathbb{R}$ packaged as a `ClosedBoundedConvex ℝ`. -/
def unitIntervalReal : ClosedBoundedConvex ℝ :=
  ⟨Set.Icc 0 1, convex_Icc 0 1, isClosed_Icc, Metric.isBounded_Icc 0 1,
    Set.nonempty_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `ClosedBoundedConvex.unitIntervalReal`. -/
theorem unitIntervalReal_def : unitIntervalReal = ⟨Set.Icc 0 1, convex_Icc 0 1, isClosed_Icc,
    Metric.isBounded_Icc 0 1, Set.nonempty_Icc.mpr zero_le_one⟩ := by rfl

/-- The underlying set of `unitIntervalReal` is `Set.Icc 0 1`. -/
@[simp, grind =]
theorem coe_unitIntervalReal : (unitIntervalReal : Set ℝ) = Set.Icc 0 1 := by rfl

/-- Explicit support function of $[0, 1] \subset \mathbb{R}$: $h_{[0, 1]}(f) = \max(f(1), 0)$. -/
theorem supportFun_unitIntervalReal (f : StrongDual ℝ ℝ) :
    unitIntervalReal.supportFun f = max (f 1) 0 := by
  refine le_antisymm (unitIntervalReal.supportFun_le_iff.mpr fun x hx ↦ ?_)
    (max_le (unitIntervalReal.apply_le_supportFun f ⟨zero_le_one, le_rfl⟩)
      (by simpa [_root_.map_zero] using
        unitIntervalReal.apply_le_supportFun f ⟨le_rfl, zero_le_one⟩))
  rw [show f x = x * f 1 by simpa [smul_eq_mul] using _root_.map_smul f x (1 : ℝ)]
  rcases le_total 0 (f 1) with hf1 | hf1
  · exact (mul_le_of_le_one_left hf1 hx.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos hx.1 hf1).trans (le_max_right _ _)

/-- Sharpness of `0 ≤ c` in `radstromEmbedding_smul_of_nonneg`: on `[0, 1] ⊂ ℝ`, scalar dilation
by `-1` does not commute with `radstromEmbedding`. -/
theorem radstromEmbedding_neg_one_smul_unitIntervalReal_ne :
    ((-1 : ℝ) • unitIntervalReal).radstromEmbedding ≠
      (-1 : ℝ) • unitIntervalReal.radstromEmbedding := by
  intro h
  have hval := congrArg (fun φ ↦ φ ⟨ContinuousLinearMap.id ℝ ℝ,
    by simp [ContinuousLinearMap.norm_id]⟩) h
  simp [supportFun_unitIntervalReal] at hval

/-- Concrete Rådström ball-norm evaluation in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_radstromEmbedding_sub_closedBalls_euclideanFinTwo :
    ‖(closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).radstromEmbedding -
      (closedBall (EuclideanSpace.single (0 : Fin 2) (3 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 2)).radstromEmbedding‖ = 4 := by
  rw [norm_radstromEmbedding_sub, dist_closedBall, dist_zero_left, PiLp.norm_single]; norm_num

/-- Concrete dual unit-sphere Rådström norm evaluation in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sphereRadstromEmbedding_sub_closedBalls_euclideanFinTwo :
    ‖(closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).sphereRadstromEmbedding -
      (closedBall (EuclideanSpace.single (0 : Fin 2) (3 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 2)).sphereRadstromEmbedding‖ = 4 := by
  rw [norm_sphereRadstromEmbedding_sub, dist_closedBall, dist_zero_left, PiLp.norm_single]
  norm_num

/-- Infinite-dimensional non-compact witness in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem norm_radstromEmbedding_closedBall_lpTwo :
    ‖(closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) zero_le_one).radstromEmbedding‖ = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (x : ℕ → ℝ) 0) h; simp at h0⟩⟩
  have hdist := dist_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 zero_le_one le_rfl
  have hzero : closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) le_rfl = 0 :=
    ClosedBoundedConvex.ext <| by ext x; simp [Set.mem_zero]
  rw [hzero, ← norm_radstromEmbedding_sub, radstromEmbedding_zero, sub_zero] at hdist
  simpa using hdist

end Witnesses
end ClosedBoundedConvex
