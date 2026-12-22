module

public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.Algebra.YangBaxter.SkewBrace
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Group.End
import Mathlib.Data.Bool.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Strong Semilattice Solutions of the Yang--Baxter Equation and Finite Brace Periods

This module formalizes **strong semilattices of set-theoretic Yang--Baxter solutions** over an
arbitrary meet-semilattice $Y$ (Catino--Colazzo--Stefanelli), together with iteration and period
theorems and the parity theorem for the period of the Guarnieri--Vendramin braid solution of a
finite nontrivial skew left brace (Smoktunowicz--Vendramin).

## Main declarations

- `YangBaxter.SolutionBundle`: a bundle $(Y; X_\alpha, r_\alpha; \phi_{\alpha,\beta})$ over a
  meet-semilattice $Y$ of maps $r_\alpha : X_\alpha \times X_\alpha \to X_\alpha \times X_\alpha$
  with functorial connecting solution homomorphisms $\phi_{\alpha,\beta} : X_\alpha \to X_\beta$
  for $\beta \le \alpha$.
- `YangBaxter.SolutionBundle.r_map`, `YangBaxter.SolutionBundle.const`: homomorphism transport
  law and constant strong semilattice bundles.
- `YangBaxter.StrongSemilatticeSolution`: the induced map on $(\Sigma \alpha, X_\alpha)^2$
  mapping $(\langle \alpha, x \rangle, \langle \beta, y \rangle)$ into the meet fiber
  $\alpha \sqcap \beta$ via $r_{\alpha \sqcap \beta}(\phi_{\alpha, \alpha \sqcap \beta}(x),
  \phi_{\beta, \alpha \sqcap \beta}(y))$, with API lemmas `strongSemilatticeSolution_def`,
  `strongSemilatticeSolution_apply`, `strongSemilatticeSolution_fst_fst`, and
  `strongSemilatticeSolution_snd_fst`.
- `YangBaxter.StrongSemilatticeSolution.isYBESolution`: if every fiber map $r_\alpha$ solves the
  set-theoretic Yang--Baxter (braid) equation, then so does `StrongSemilatticeSolution B`.
- `YangBaxter.StrongSemilatticeSolution.iterate_succ_apply`,
  `YangBaxter.StrongSemilatticeSolution.iterate_succ_eq_self_of_forall_iterate`,
  `YangBaxter.StrongSemilatticeSolution.iterate_cubic_of_involutive`,
  `YangBaxter.StrongSemilatticeSolution.iterate_lcm_orderOf`,
  `YangBaxter.StrongSemilatticeSolution.two_dvd_lcm_orderOf_of_skewLeftBrace`: iteration formula,
  common-period theorem $R^{m+1} = R$, cubic law $R^3 = R$ for involutive fibers, finite
  LCM-period theorem, and even-period corollary when a fiber is a nontrivial finite skew left
  brace.
- `SkewLeftBrace.toBraidSolution_zero_left`, `SkewLeftBrace.toBraidSolution_zero_right`,
  `SkewLeftBrace.iterate_toBraidSolution_zero_left`,
  `SkewLeftBrace.sq_toBraidSolution_zero_left`,
  `SkewLeftBrace.two_dvd_orderOf_toBraidSolution`,
  `SkewLeftBrace.orderOf_pos_and_two_dvd_toBraidSolution`: parity and positivity of the order
  of the Guarnieri--Vendramin braid solution of any nontrivial (and finite) skew left brace.
- `YangBaxter.exists_nontrivial_strongSemilatticeSolution`,
  `YangBaxter.exists_nontrivial_involutive_strongSemilatticeSolution`,
  `YangBaxter.exists_nontrivial_not_isYBESolution_strongSemilatticeSolution`: concrete positive,
  sharpness, and negative witnesses on `Bool`, `ZMod 2`, and `Equiv.Perm (Fin 3)`.

## References

* Francesco Catino, Marzia Mazzotta, Paola Stefanelli, *Solutions of the Yang-Baxter equation
  and strong semilattices of skew braces*, arXiv:2307.03540 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v

namespace YangBaxter

/-! ### Section 1: Solution Bundles and Strong Semilattice Solutions -/

section SolutionBundleDefs

/-- A **strong semilattice bundle of set-theoretic maps** $(Y; X_\alpha, r_\alpha;
\phi_{\alpha,\beta})$ over a meet-semilattice $Y$: each fiber $X_\alpha$ carries a map
$r_\alpha : X_\alpha \times X_\alpha \to X_\alpha \times X_\alpha$, and each order relation
$\beta \le \alpha$ is equipped with a connecting solution homomorphism
$\phi_{\alpha,\beta} : X_\alpha \to X_\beta$ satisfying functoriality. -/
@[ext] structure SolutionBundle (Y : Type u) [SemilatticeInf Y] (X : Y → Type v)
    (r : ∀ α : Y, X α × X α → X α × X α) where
  /-- Connecting map $\phi_{\alpha,\beta} : X_\alpha \to X_\beta$ for $\beta \le \alpha$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → X α → X β
  /-- Identity law $\phi_{\alpha,\alpha}(x) = x$. -/
  map_refl : ∀ (α : Y) (x : X α), map le_rfl x = x
  /-- Functoriality law $\phi_{\beta,\gamma}(\phi_{\alpha,\beta}(x)) =
  \phi_{\alpha,\gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : X α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x
  /-- Each connecting map $\phi_{\alpha,\beta}$ is a solution homomorphism from
  $(X_\alpha, r_\alpha)$ to $(X_\beta, r_\beta)$. -/
  isSolHom : ∀ ⦃α β : Y⦄ (h : β ≤ α), IsSolHom (r α) (r β) (map h)

attribute [simp, grind =] SolutionBundle.map_refl SolutionBundle.map_comp

namespace SolutionBundle

section

variable {Y : Type u} [SemilatticeInf Y] {X : Y → Type v}
  {r : ∀ α : Y, X α × X α → X α × X α}

/-- Connecting maps intertwine the fiber maps $r_\alpha$ and $r_\beta$. -/
theorem r_map (B : SolutionBundle Y X r) {α β : Y} (h : β ≤ α) (x y : X α) :
    r β (B.map h x, B.map h y) = (B.map h (r α (x, y)).1, B.map h (r α (x, y)).2) :=
  B.isSolHom h x y

end

/-- Constant strong semilattice bundle over $Y$ with fixed fiber $(X_0, r_0)$ and identity
connecting maps. -/
@[expose] def const (Y : Type u) [SemilatticeInf Y] (X₀ : Type v) (r₀ : X₀ × X₀ → X₀ × X₀) :
    SolutionBundle Y (fun _ ↦ X₀) (fun _ ↦ r₀) where
  map _ _ _ := id
  map_refl _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  isSolHom _ _ _ := isSolHom_id r₀

@[simp, grind =]
theorem const_map (Y : Type u) [SemilatticeInf Y] (X₀ : Type v) (r₀ : X₀ × X₀ → X₀ × X₀)
    {α β : Y} (h : β ≤ α) (x : X₀) : (const Y X₀ r₀).map h x = x := by rfl

end SolutionBundle

variable {Y : Type u} [SemilatticeInf Y] {X : Y → Type v}
  {r : ∀ α : Y, X α × X α → X α × X α}

/-- The **strong semilattice solution** induced by a `YangBaxter.SolutionBundle` $B$ on the
disjoint union $\Sigma_{\alpha \in Y} X_\alpha$, mapping
$(\langle \alpha, x \rangle, \langle \beta, y \rangle)$ to
$(\langle \alpha \sqcap \beta, p_1 \rangle, \langle \alpha \sqcap \beta, p_2 \rangle)$
where $p = r_{\alpha \sqcap \beta}(\phi_{\alpha, \alpha \sqcap \beta}(x),
\phi_{\beta, \alpha \sqcap \beta}(y))$. -/
@[expose] def StrongSemilatticeSolution (B : SolutionBundle Y X r) :
    (Σ α, X α) × (Σ α, X α) → (Σ α, X α) × (Σ α, X α) :=
  fun q ↦
    let p := r (q.1.1 ⊓ q.2.1) (B.map inf_le_left q.1.2, B.map inf_le_right q.2.2)
    (⟨q.1.1 ⊓ q.2.1, p.1⟩, ⟨q.1.1 ⊓ q.2.1, p.2⟩)

/-- Definitional equality for `YangBaxter.StrongSemilatticeSolution`. -/
theorem strongSemilatticeSolution_def (B : SolutionBundle Y X r) :
    StrongSemilatticeSolution B = fun q ↦
      let p := r (q.1.1 ⊓ q.2.1) (B.map inf_le_left q.1.2, B.map inf_le_right q.2.2)
      (⟨q.1.1 ⊓ q.2.1, p.1⟩, ⟨q.1.1 ⊓ q.2.1, p.2⟩) := by rfl

@[simp, grind =]
theorem strongSemilatticeSolution_apply (B : SolutionBundle Y X r)
    (α β : Y) (x : X α) (y : X β) :
    StrongSemilatticeSolution B (⟨α, x⟩, ⟨β, y⟩) =
      (⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left x, B.map inf_le_right y)).1⟩,
       ⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left x, B.map inf_le_right y)).2⟩) := by rfl

@[simp, grind =]
theorem strongSemilatticeSolution_fst_fst (B : SolutionBundle Y X r)
    (q : (Σ α, X α) × (Σ α, X α)) :
    (StrongSemilatticeSolution B q).1.1 = q.1.1 ⊓ q.2.1 := by rfl

@[simp, grind =]
theorem strongSemilatticeSolution_snd_fst (B : SolutionBundle Y X r)
    (q : (Σ α, X α) × (Σ α, X α)) :
    (StrongSemilatticeSolution B q).2.1 = q.1.1 ⊓ q.2.1 := by rfl

end SolutionBundleDefs

/-! ### Section 2: Yang--Baxter Property and Iteration / Period Theorems -/

namespace StrongSemilatticeSolution

variable {Y : Type u} [SemilatticeInf Y] {X : Y → Type v}
  {r : ∀ α : Y, X α × X α → X α × X α}

private lemma sigma_r_congr (B : SolutionBundle Y X r) {α₁ α₂ δ η : Y} (h : η = δ)
    (h₁ : η ≤ α₁) (h₂ : η ≤ α₂) (h₁' : δ ≤ α₁) (h₂' : δ ≤ α₂)
    (x : X α₁) (y : X α₂) :
    (Sigma.mk η (r η (B.map h₁ x, B.map h₂ y)).1,
      Sigma.mk η (r η (B.map h₁ x, B.map h₂ y)).2) =
      (Sigma.mk δ (r δ (B.map h₁' x, B.map h₂' y)).1,
        Sigma.mk δ (r δ (B.map h₁' x, B.map h₂' y)).2) := by
  subst h
  rfl

private lemma sigma_r_congr_eq (B : SolutionBundle Y X r) {δ η : Y} (h : η = δ)
    (h₁ : η ≤ δ) (h₂ : η ≤ δ) (x y : X δ) :
    (Sigma.mk η (r η (B.map h₁ x, B.map h₂ y)).1,
      Sigma.mk η (r η (B.map h₁ x, B.map h₂ y)).2) =
      (Sigma.mk δ (r δ (x, y)).1, Sigma.mk δ (r δ (x, y)).2) := by
  rw [sigma_r_congr B h h₁ h₂ le_rfl le_rfl x y, B.map_refl, B.map_refl]

/-- Evaluation of `YangBaxter.StrongSemilatticeSolution` when $\alpha \le \beta$. -/
theorem of_le (B : SolutionBundle Y X r) {α β : Y} (h : α ≤ β) (x : X α) (y : X β) :
    StrongSemilatticeSolution B (⟨α, x⟩, ⟨β, y⟩) =
      (⟨α, (r α (x, B.map h y)).1⟩, ⟨α, (r α (x, B.map h y)).2⟩) := by
  rw [strongSemilatticeSolution_apply,
    sigma_r_congr B (inf_eq_left.mpr h) inf_le_left inf_le_right le_rfl h x y, B.map_refl]

/-- Evaluation of `YangBaxter.StrongSemilatticeSolution` when $\beta \le \alpha$. -/
theorem of_le_right (B : SolutionBundle Y X r) {α β : Y} (h : β ≤ α) (x : X α) (y : X β) :
    StrongSemilatticeSolution B (⟨α, x⟩, ⟨β, y⟩) =
      (⟨β, (r β (B.map h x, y)).1⟩, ⟨β, (r β (B.map h x, y)).2⟩) := by
  rw [strongSemilatticeSolution_apply,
    sigma_r_congr B (inf_eq_right.mpr h) inf_le_left inf_le_right h le_rfl x y, B.map_refl]

/-- Evaluation of `YangBaxter.StrongSemilatticeSolution` on two elements in the same fiber
$X_\alpha$. -/
theorem mk_same (B : SolutionBundle Y X r) {α : Y} (x y : X α) :
    StrongSemilatticeSolution B (⟨α, x⟩, ⟨α, y⟩) =
      (⟨α, (r α (x, y)).1⟩, ⟨α, (r α (x, y)).2⟩) := by
  rw [of_le B le_rfl x y, B.map_refl]

/-- Each fiber inclusion $X_\alpha \hookrightarrow \Sigma_{\gamma \in Y} X_\gamma$ is a
solution homomorphism into `YangBaxter.StrongSemilatticeSolution B`. -/
theorem isSolHom_sigmaMk (B : SolutionBundle Y X r) (α : Y) :
    IsSolHom (r α) (StrongSemilatticeSolution B) (Sigma.mk α) :=
  fun x y ↦ mk_same B x y

private lemma lhs_triple_eval (B : SolutionBundle Y X r) (α β γ : Y)
    (x : X α) (y : X β) (z : X γ) :
    let R := StrongSemilatticeSolution B
    let δ := (α ⊓ β) ⊓ γ
    let x₀ := B.map (inf_le_left.trans inf_le_left : δ ≤ α) x
    let y₀ := B.map (inf_le_left.trans inf_le_right : δ ≤ β) y
    let z₀ := B.map (inf_le_right : δ ≤ γ) z
    let t := map12 (r δ) (map23 (r δ) (map12 (r δ) (x₀, y₀, z₀)))
    map12 R (map23 R (map12 R (⟨α, x⟩, ⟨β, y⟩, ⟨γ, z⟩))) =
      (⟨δ, t.1⟩, ⟨δ, t.2.1⟩, ⟨δ, t.2.2⟩) := by
  intro R δ x₀ y₀ z₀ t
  simp only [R, map12_apply, map23_apply, strongSemilatticeSolution_apply]
  set u₁ := (r (α ⊓ β) (B.map inf_le_left x, B.map inf_le_right y)).1
  set v₁ := (r (α ⊓ β) (B.map inf_le_left x, B.map inf_le_right y)).2
  have h1 : B.map (inf_le_left : δ ≤ α ⊓ β) u₁ = (r δ (x₀, y₀)).1 := by
    have hr := B.r_map (inf_le_left : δ ≤ α ⊓ β) (B.map inf_le_left x) (B.map inf_le_right y)
    simp only [B.map_comp] at hr
    exact (congr_arg Prod.fst hr).symm
  have h2 : B.map (inf_le_left : δ ≤ α ⊓ β) v₁ = (r δ (x₀, y₀)).2 := by
    have hr := B.r_map (inf_le_left : δ ≤ α ⊓ β) (B.map inf_le_left x) (B.map inf_le_right y)
    simp only [B.map_comp] at hr
    exact (congr_arg Prod.snd hr).symm
  set p₂ := r δ (B.map (inf_le_left : δ ≤ α ⊓ β) v₁, B.map inf_le_right z)
  have hp₂ : p₂ = r δ ((r δ (x₀, y₀)).2, z₀) := by
    dsimp only [p₂]
    rw [h2]
  have hL : (α ⊓ β) ⊓ δ = δ := inf_eq_right.mpr inf_le_left
  have hpair := sigma_r_congr B hL inf_le_left inf_le_right
    (inf_le_left : δ ≤ α ⊓ β) (le_rfl : δ ≤ δ) u₁ p₂.1
  rw [B.map_refl, h1, hp₂] at hpair
  have hf := congr_arg Prod.fst hpair
  have hs := congr_arg Prod.snd hpair
  simp only [t, map12_apply, map23_apply]
  change (Sigma.mk ((α ⊓ β) ⊓ δ)
        (r ((α ⊓ β) ⊓ δ) (B.map inf_le_left u₁, B.map inf_le_right p₂.1)).1,
      Sigma.mk ((α ⊓ β) ⊓ δ)
        (r ((α ⊓ β) ⊓ δ) (B.map inf_le_left u₁, B.map inf_le_right p₂.1)).2,
      Sigma.mk δ p₂.2) = _
  rw [hp₂]
  exact Prod.ext hf (Prod.ext hs rfl)

private lemma sigma_triple_congr (B : SolutionBundle Y X r) {α β γ δ η : Y} (h : η = δ)
    (h₁ : η ≤ α) (h₂ : η ≤ β) (h₃ : η ≤ γ)
    (h₁' : δ ≤ α) (h₂' : δ ≤ β) (h₃' : δ ≤ γ)
    (x : X α) (y : X β) (z : X γ) :
    let t := map23 (r η) (map12 (r η) (map23 (r η) (B.map h₁ x, B.map h₂ y, B.map h₃ z)))
    let t' := map23 (r δ) (map12 (r δ) (map23 (r δ) (B.map h₁' x, B.map h₂' y, B.map h₃' z)))
    (Sigma.mk η t.1, Sigma.mk η t.2.1, Sigma.mk η t.2.2) =
      (Sigma.mk δ t'.1, Sigma.mk δ t'.2.1, Sigma.mk δ t'.2.2) := by
  subst h
  rfl

private lemma rhs_triple_eval (B : SolutionBundle Y X r) (α β γ : Y)
    (x : X α) (y : X β) (z : X γ) :
    let R := StrongSemilatticeSolution B
    let δ := (α ⊓ β) ⊓ γ
    let x₀ := B.map (inf_le_left.trans inf_le_left : δ ≤ α) x
    let y₀ := B.map (inf_le_left.trans inf_le_right : δ ≤ β) y
    let z₀ := B.map (inf_le_right : δ ≤ γ) z
    let t := map23 (r δ) (map12 (r δ) (map23 (r δ) (x₀, y₀, z₀)))
    map23 R (map12 R (map23 R (⟨α, x⟩, ⟨β, y⟩, ⟨γ, z⟩))) =
      (⟨δ, t.1⟩, ⟨δ, t.2.1⟩, ⟨δ, t.2.2⟩) := by
  intro R δ x₀ y₀ z₀ t
  simp only [R, map12_apply, map23_apply, strongSemilatticeSolution_apply]
  set δR := α ⊓ (β ⊓ γ)
  have hR_eq : δR = δ := (inf_assoc α β γ).symm
  set u₁ := (r (β ⊓ γ) (B.map inf_le_left y, B.map inf_le_right z)).1
  set v₁ := (r (β ⊓ γ) (B.map inf_le_left y, B.map inf_le_right z)).2
  have h1 : B.map (inf_le_right : δR ≤ β ⊓ γ) u₁ =
      (r δR (B.map (inf_le_right.trans inf_le_left) y,
        B.map (inf_le_right.trans inf_le_right) z)).1 := by
    have hr := B.r_map (inf_le_right : δR ≤ β ⊓ γ) (B.map inf_le_left y) (B.map inf_le_right z)
    simp only [B.map_comp] at hr
    exact (congr_arg Prod.fst hr).symm
  have h2 : B.map (inf_le_right : δR ≤ β ⊓ γ) v₁ =
      (r δR (B.map (inf_le_right.trans inf_le_left) y,
        B.map (inf_le_right.trans inf_le_right) z)).2 := by
    have hr := B.r_map (inf_le_right : δR ≤ β ⊓ γ) (B.map inf_le_left y) (B.map inf_le_right z)
    simp only [B.map_comp] at hr
    exact (congr_arg Prod.snd hr).symm
  set p₂ := r δR (B.map (inf_le_left : δR ≤ α) x, B.map (inf_le_right : δR ≤ β ⊓ γ) u₁)
  have hp₂ : p₂ = r δR (B.map (inf_le_left : δR ≤ α) x,
      (r δR (B.map (inf_le_right.trans inf_le_left) y,
        B.map (inf_le_right.trans inf_le_right) z)).1) := by
    dsimp only [p₂]
    rw [h1]
  have hR_idem : δR ⊓ (β ⊓ γ) = δR := inf_eq_left.mpr inf_le_right
  have hpair := sigma_r_congr B hR_idem inf_le_left inf_le_right
    (le_rfl : δR ≤ δR) (inf_le_right : δR ≤ β ⊓ γ) p₂.2 v₁
  rw [B.map_refl, h2, hp₂] at hpair
  change (Sigma.mk δR p₂.1,
      (Sigma.mk (δR ⊓ (β ⊓ γ))
        (r (δR ⊓ (β ⊓ γ)) (B.map inf_le_left p₂.2, B.map inf_le_right v₁)).1,
       Sigma.mk (δR ⊓ (β ⊓ γ))
        (r (δR ⊓ (β ⊓ γ)) (B.map inf_le_left p₂.2, B.map inf_le_right v₁)).2)) = _
  rw [hp₂]
  have htri := sigma_triple_congr B hR_eq inf_le_left (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) inf_le_right x y z
  simp only [map23_apply, map12_apply] at htri
  refine Eq.trans ?_ htri
  exact Prod.ext rfl hpair

/-- **Catino--Colazzo--Stefanelli theorem**: if every fiber map $r_\alpha$ ($\alpha \in Y$)
is a set-theoretic solution of the Yang--Baxter equation, then the strong semilattice map
`YangBaxter.StrongSemilatticeSolution B` is a set-theoretic solution of the Yang--Baxter
equation on $\Sigma_{\alpha \in Y} X_\alpha$. -/
theorem isYBESolution (B : SolutionBundle Y X r) (hr : ∀ α : Y, IsYBESolution (r α)) :
    IsYBESolution (StrongSemilatticeSolution B) := by
  rw [isYBESolution_iff_forall]
  intro ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩
  rw [lhs_triple_eval B α β γ x y z, rhs_triple_eval B α β γ x y z]
  have hybe := (isYBESolution_iff_forall (r ((α ⊓ β) ⊓ γ))).mp (hr ((α ⊓ β) ⊓ γ))
    (B.map (inf_le_left.trans inf_le_left) x)
    (B.map (inf_le_left.trans inf_le_right) y)
    (B.map inf_le_right z)
  rw [hybe]

/-- Explicit formula for the $(n+1)$-fold iterate of `YangBaxter.StrongSemilatticeSolution B`
for every $n \in \mathbb{N}$. -/
theorem iterate_succ_apply (B : SolutionBundle Y X r) (n : ℕ)
    (α β : Y) (x : X α) (y : X β) :
    (StrongSemilatticeSolution B)^[n + 1] (⟨α, x⟩, ⟨β, y⟩) =
      (fun p ↦ (⟨α ⊓ β, p.1⟩, ⟨α ⊓ β, p.2⟩))
        ((r (α ⊓ β))^[n + 1] (B.map inf_le_left x, B.map inf_le_right y)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one, Function.iterate_one, strongSemilatticeSolution_apply]
  | succ n ih =>
    conv_lhs => rw [Function.iterate_succ_apply', ih]
    conv_rhs => rw [Function.iterate_succ_apply']
    set q := (r (α ⊓ β))^[n + 1] (B.map inf_le_left x, B.map inf_le_right y)
    dsimp only
    rw [strongSemilatticeSolution_apply]
    exact sigma_r_congr_eq B (inf_idem (α ⊓ β)) inf_le_left inf_le_right q.1 q.2

/-- If $m \ge 1$ and every fiber map satisfies $r_\alpha^m = \mathrm{id}$, then the strong
semilattice solution satisfies $R^{m + 1} = R$. -/
theorem iterate_succ_eq_self_of_forall_iterate (B : SolutionBundle Y X r)
    {m : ℕ} (hm : 1 ≤ m) (hiter : ∀ α : Y, (r α)^[m] = id) :
    (StrongSemilatticeSolution B)^[m + 1] = StrongSemilatticeSolution B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  funext ⟨⟨α, x⟩, ⟨β, y⟩⟩
  rw [iterate_succ_apply, Function.iterate_succ', Function.comp_apply, hiter (α ⊓ β), id_eq,
    strongSemilatticeSolution_apply]

/-- If every fiber map $r_\alpha$ is an involutive Yang--Baxter solution, then
`YangBaxter.StrongSemilatticeSolution B` satisfies the cubic relation $R^3 = R$. -/
theorem iterate_cubic_of_involutive (B : SolutionBundle Y X r)
    (hinv : ∀ α : Y, IsInvolutiveYBESolution (r α)) :
    (StrongSemilatticeSolution B)^[3] = StrongSemilatticeSolution B :=
  iterate_succ_eq_self_of_forall_iterate B (by decide : 1 ≤ 2) fun α ↦
    funext fun p ↦ (hinv α).2 p

/-- **Finite period and LCM theorem**: if $Y$ is finite, every fiber $X_\alpha$ is finite, and
every fiber map $r_\alpha$ is bijective with permutation order $p(\alpha)$, then the global
period $m = \mathrm{lcm}_{\alpha \in Y}\, p(\alpha)$ satisfies $m \ge 1$ and $R^{m + 1} = R$;
moreover, if at least one fiber has even order $2 \mid p(\alpha)$, then $2 \mid m$. -/
theorem iterate_lcm_orderOf [Fintype Y] [∀ α, Finite (X α)]
    (B : SolutionBundle Y X r) (hbij : ∀ α : Y, Function.Bijective (r α)) :
    let p : Y → ℕ := fun α ↦ orderOf (Equiv.ofBijective (r α) (hbij α))
    let m : ℕ := Finset.univ.lcm p
    1 ≤ m ∧
      (StrongSemilatticeSolution B)^[m + 1] = StrongSemilatticeSolution B ∧
      ((∃ α, 2 ∣ p α) → 2 ∣ m) := by
  intro p m
  have hp_pos : ∀ α : Y, 0 < p α := fun α ↦ orderOf_pos (Equiv.ofBijective (r α) (hbij α))
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [Finset.lcm_eq_zero_iff] at hm0
    obtain ⟨α, _, hα0⟩ := hm0
    exact (hp_pos α).ne' hα0
  have hm_ge : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm_ne)
  have hiter : ∀ α : Y, (r α)^[m] = id := by
    intro α
    set e := Equiv.ofBijective (r α) (hbij α)
    have hdvd : orderOf e ∣ m := Finset.dvd_lcm (Finset.mem_univ α)
    have hpow : e ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    funext q
    have hcoe : (e ^ m) q = q := by rw [hpow]; rfl
    rw [Equiv.Perm.coe_pow] at hcoe
    exact hcoe
  refine ⟨hm_ge, iterate_succ_eq_self_of_forall_iterate B hm_ge hiter, ?_⟩
  rintro ⟨α, hα⟩
  exact dvd_trans hα (Finset.dvd_lcm (Finset.mem_univ α))

end StrongSemilatticeSolution

end YangBaxter

/-! ### Section 3: Even Period of Finite Nontrivial Skew Left Brace Solutions -/

namespace SkewLeftBrace

section OrderParity

variable {A : Type*} [SkewLeftBrace A]

/-- On a skew left brace $A$, `SkewLeftBrace.toBraidSolution A (0, b) = (b, 0)` for all
$b \in A$. -/
theorem toBraidSolution_zero_left (b : A) : toBraidSolution A (0, b) = (b, 0) := by
  rw [toBraidSolution_apply, lambdaFun_zero, rhoFun_eq_lambdaFun_inv_mul, lambdaFun_zero,
    zero_mul, inv_mul_cancel, one_eq_zero]

/-- On a skew left brace $A$, `SkewLeftBrace.toBraidSolution A (b, 0) = (0, b)` for all
$b \in A$. -/
theorem toBraidSolution_zero_right (b : A) : toBraidSolution A (b, 0) = (0, b) := by
  rw [toBraidSolution_apply, lambdaFun_apply, mul_zero, neg_add_cancel, rhoFun_zero]

/-- Iterating `SkewLeftBrace.toBraidSolution A` on $(0, b)$ alternates between $(0, b)$ and
$(b, 0)$ according to the parity of the step count. -/
theorem iterate_toBraidSolution_zero_left (k : ℕ) (b : A) :
    (toBraidSolution A)^[k] (0, b) = if Even k then (0, b) else (b, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), toBraidSolution_zero_left]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), toBraidSolution_zero_right]

/-- Squaring the Guarnieri--Vendramin braid permutation fixes every $(0, b)$. -/
theorem sq_toBraidSolution_zero_left (b : A) :
    (Equiv.ofBijective (toBraidSolution A) bijective_toBraidSolution ^ 2) (0, b) = (0, b) := by
  rw [Equiv.Perm.coe_pow]
  change (toBraidSolution A)^[2] (0, b) = (0, b)
  rw [iterate_toBraidSolution_zero_left 2 b]
  simp only [even_two, ↓reduceIte]

/-- **Smoktunowicz--Vendramin parity theorem**: for any nontrivial skew left brace $A$, the
order of the Guarnieri--Vendramin braid permutation `toBraidSolution A` on $A \times A$ is
even (taking the value $0$ if the permutation has infinite order). -/
theorem two_dvd_orderOf_toBraidSolution [Nontrivial A] :
    2 ∣ orderOf (Equiv.ofBijective (toBraidSolution A) bijective_toBraidSolution) := by
  set e : Equiv.Perm (A × A) :=
    Equiv.ofBijective (toBraidSolution A) bijective_toBraidSolution
  obtain ⟨b, hb⟩ := exists_ne (0 : A)
  have hpow : e ^ orderOf e = 1 := pow_orderOf_eq_one e
  have hfix : (toBraidSolution A)^[orderOf e] (0, b) = (0, b) := by
    have h1 : (e ^ orderOf e) (0, b) = (0, b) := by rw [hpow]; rfl
    rw [Equiv.Perm.coe_pow] at h1
    exact h1
  rw [iterate_toBraidSolution_zero_left] at hfix
  have heven : Even (orderOf e) := by
    by_contra hodd
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)] at hfix
    exact hb (congr_arg Prod.fst hfix)
  exact even_iff_two_dvd.mp heven

/-- **Smoktunowicz--Vendramin finite-order parity theorem**: for any finite nontrivial skew
left brace $A$, the Guarnieri--Vendramin braid permutation `toBraidSolution A` on $A \times A$
has strictly positive even order. -/
theorem orderOf_pos_and_two_dvd_toBraidSolution [Finite A] [Nontrivial A] :
    let e := Equiv.ofBijective (toBraidSolution A) bijective_toBraidSolution
    0 < orderOf e ∧ 2 ∣ orderOf e :=
  ⟨orderOf_pos _, two_dvd_orderOf_toBraidSolution⟩

end OrderParity

end SkewLeftBrace

namespace YangBaxter

namespace StrongSemilatticeSolution

/-- If a finite bijective strong semilattice bundle has at least one fiber equivalent to the
Guarnieri--Vendramin braid solution of a nontrivial skew left brace, then the LCM period of
the bundle is even. -/
theorem two_dvd_lcm_orderOf_of_skewLeftBrace {Y : Type u} [SemilatticeInf Y] [Fintype Y]
    {X : Y → Type v} [∀ α, Finite (X α)] {r : ∀ α : Y, X α × X α → X α × X α}
    (B : SolutionBundle Y X r) (hbij : ∀ α : Y, Function.Bijective (r α))
    (hbrace : ∃ (α₀ : Y) (A : Type v) (_ : SkewLeftBrace A) (_ : Nontrivial A),
      Nonempty (SolEquiv (r α₀) (SkewLeftBrace.toBraidSolution A))) :
    2 ∣ Finset.univ.lcm (fun α ↦ orderOf (Equiv.ofBijective (r α) (hbij α))) := by
  obtain ⟨α₀, A, hSB, hNontriv, ⟨e⟩⟩ := hbrace
  refine (iterate_lcm_orderOf B hbij).2.2 ⟨α₀, ?_⟩
  set σ : Equiv.Perm (X α₀ × X α₀) := Equiv.ofBijective (r α₀) (hbij α₀)
  set τ : Equiv.Perm (A × A) :=
    Equiv.ofBijective (SkewLeftBrace.toBraidSolution A) SkewLeftBrace.bijective_toBraidSolution
  have hσ_coe : (σ : X α₀ × X α₀ → X α₀ × X α₀) = r α₀ := rfl
  have hτ_coe : (τ : A × A → A × A) = SkewLeftBrace.toBraidSolution A := rfl
  have hconj : ∀ k : ℕ, σ ^ k = 1 ↔ τ ^ k = 1 := by
    intro k
    have hiter : ∀ m : ℕ, ∀ p : X α₀ × X α₀,
        Prod.map e e ((r α₀)^[m] p) =
          (SkewLeftBrace.toBraidSolution A)^[m] (Prod.map e e p) := by
      intro m p
      induction m generalizing p with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← e.map_prod ((r α₀)^[m] p), ih]
    constructor
    · intro hσ
      refine Equiv.ext fun ⟨a, b⟩ ↦ ?_
      have h1 : (σ ^ k) (SolEquiv.symm e a, SolEquiv.symm e b) =
          (SolEquiv.symm e a, SolEquiv.symm e b) := by
        rw [hσ]; rfl
      rw [Equiv.Perm.coe_pow, hσ_coe] at h1
      have h2 := congr_arg (Prod.map e e) h1
      rw [hiter] at h2
      simpa only [Equiv.Perm.coe_pow, hτ_coe, Prod.map_apply, SolEquiv.apply_symm_apply,
        Equiv.Perm.coe_one, id_eq] using h2
    · intro hτ
      refine Equiv.ext fun ⟨x, y⟩ ↦ ?_
      have h1 : (τ ^ k) (e x, e y) = (e x, e y) := by
        rw [hτ]; rfl
      rw [Equiv.Perm.coe_pow, hτ_coe] at h1
      have h2 : Prod.map e e ((r α₀)^[k] (x, y)) = Prod.map e e (x, y) := by
        rw [hiter]
        exact h1
      rw [Equiv.Perm.coe_pow, hσ_coe]
      exact (e.bijective.prodMap e.bijective).injective h2
  have hord : orderOf σ = orderOf τ := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_iff_pow_eq_one.mpr ((hconj (orderOf τ)).mpr (pow_orderOf_eq_one τ))
    · exact orderOf_dvd_iff_pow_eq_one.mpr ((hconj (orderOf σ)).mp (pow_orderOf_eq_one σ))
  dsimp only
  rw [hord]
  exact SkewLeftBrace.two_dvd_orderOf_toBraidSolution

end StrongSemilatticeSolution

/-! ### Section 4: Concrete Witnesses on `Bool`, `ZMod 2`, and `Equiv.Perm (Fin 3)` -/

section Witnesses

private abbrev permFiberType : Bool → Type
  | true => TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  | false => TrivialSkewLeftBrace (ZMod 2)

private instance instFinitePermFiber (α : Bool) : Finite (permFiberType α) := by
  cases α <;> dsimp only [permFiberType] <;> infer_instance

private instance instNontrivialPermFiber (α : Bool) : Nontrivial (permFiberType α) := by
  cases α <;> dsimp only [permFiberType] <;> infer_instance

private abbrev permFiberSol : ∀ α : Bool,
    permFiberType α × permFiberType α → permFiberType α × permFiberType α
  | true => SkewLeftBrace.toBraidSolution (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))))
  | false => SkewLeftBrace.toBraidSolution (TrivialSkewLeftBrace (ZMod 2))

private def signToZMod2 (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

private lemma signToZMod2_mul (u v : ℤˣ) :
    signToZMod2 (u * v) = signToZMod2 u + signToZMod2 v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    decide

private def permToZMod2 (x : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    TrivialSkewLeftBrace (ZMod 2) :=
  TrivialSkewLeftBrace.ofAdd (signToZMod2 (Equiv.Perm.sign (Additive.toMul x.toAdd)))

private lemma permToZMod2_mul (x y : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    permToZMod2 (x * y) = permToZMod2 x * permToZMod2 y := by
  apply TrivialSkewLeftBrace.ext
  dsimp only [permToZMod2]
  rw [TrivialSkewLeftBrace.toAdd_mul, TrivialSkewLeftBrace.toAdd_mul, toMul_add, map_mul,
    signToZMod2_mul]

private lemma permToZMod2_add (x y : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    permToZMod2 (x + y) = permToZMod2 x + permToZMod2 y := by
  apply TrivialSkewLeftBrace.ext
  dsimp only [permToZMod2]
  rw [TrivialSkewLeftBrace.toAdd_add, TrivialSkewLeftBrace.toAdd_add, toMul_add, map_mul,
    signToZMod2_mul]

private lemma permToZMod2_neg (x : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    permToZMod2 (-x) = -permToZMod2 x := by
  have h : permToZMod2 (-x) + permToZMod2 x = 0 := by
    rw [← permToZMod2_add, neg_add_cancel]
    apply TrivialSkewLeftBrace.ext
    dsimp only [permToZMod2]
    rw [TrivialSkewLeftBrace.toAdd_zero, toMul_zero, map_one]
    decide
  exact eq_neg_of_add_eq_zero_left h

private lemma permToZMod2_inv (x : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    permToZMod2 x⁻¹ = (permToZMod2 x)⁻¹ := by
  apply TrivialSkewLeftBrace.ext
  dsimp only [permToZMod2]
  rw [TrivialSkewLeftBrace.toAdd_inv, TrivialSkewLeftBrace.toAdd_inv]
  exact congr_arg TrivialSkewLeftBrace.toAdd (permToZMod2_neg x)

private def permFiberMap : ∀ ⦃α β : Bool⦄, β ≤ α → permFiberType α → permFiberType β
  | true, true, _ => id
  | false, false, _ => id
  | true, false, _ => permToZMod2
  | false, true, h => False.elim (Bool.noConfusion (h rfl))

private def permSolutionBundle : SolutionBundle Bool permFiberType permFiberSol where
  map := permFiberMap
  map_refl α x := by cases α <;> rfl
  map_comp α β γ h₁ h₂ x := by
    cases α <;> cases β <;> cases γ <;> first | rfl | exact absurd h₁ (by decide) |
      exact absurd h₂ (by decide)
  isSolHom α β h x y := by
    cases α <;> cases β
    · rfl
    · exact absurd h (by decide)
    · dsimp only [permFiberMap, permFiberSol]
      rw [SkewLeftBrace.toBraidSolution_apply, SkewLeftBrace.toBraidSolution_apply]
      refine Prod.ext ?_ ?_
      · rw [SkewLeftBrace.lambdaFun_apply, SkewLeftBrace.lambdaFun_apply,
          permToZMod2_add, permToZMod2_neg, permToZMod2_mul]
      · rw [SkewLeftBrace.rhoFun_apply, SkewLeftBrace.rhoFun_apply,
          permToZMod2_mul, permToZMod2_mul, permToZMod2_inv,
          permToZMod2_add, permToZMod2_neg, permToZMod2_mul]
    · rfl

private lemma trivialPerm_toBraidSolution_apply
    (a b : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) :
    SkewLeftBrace.toBraidSolution _ (a, b) =
      (b, TrivialSkewLeftBrace.ofAdd (Additive.ofMul
        ((Additive.toMul b.toAdd)⁻¹ * Additive.toMul a.toAdd * Additive.toMul b.toAdd))) := by
  rw [SkewLeftBrace.toBraidSolution_apply, SkewLeftBrace.lambdaFun_apply,
    SkewLeftBrace.rhoFun_apply]
  have hmul : -a + a * b = b := by
    apply TrivialSkewLeftBrace.ext
    rw [TrivialSkewLeftBrace.toAdd_add, TrivialSkewLeftBrace.toAdd_neg,
      TrivialSkewLeftBrace.toAdd_mul, neg_add_cancel_left]
  rw [hmul]
  refine Prod.ext rfl (TrivialSkewLeftBrace.ext ?_)
  rw [TrivialSkewLeftBrace.toAdd_mul, TrivialSkewLeftBrace.toAdd_mul,
    TrivialSkewLeftBrace.toAdd_inv]
  rfl

private lemma permBundle_true_apply (s₁ s₂ : permFiberType true) :
    StrongSemilatticeSolution permSolutionBundle (⟨true, s₁⟩, ⟨true, s₂⟩) =
      (⟨true, (permFiberSol true (s₁, s₂)).1⟩, ⟨true, (permFiberSol true (s₁, s₂)).2⟩) := by
  rw [strongSemilatticeSolution_apply]
  exact StrongSemilatticeSolution.sigma_r_congr_eq permSolutionBundle (inf_idem true)
    inf_le_left inf_le_right s₁ s₂

/-- Concrete nontrivial, bijective, non-involutive strong semilattice Yang--Baxter solution
built over `Bool` with upper fiber `TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`,
lower fiber `TrivialSkewLeftBrace (ZMod 2)`, and permutation-parity connecting homomorphism. -/
theorem exists_nontrivial_strongSemilatticeSolution :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (_ : Fintype Y)
      (X : Y → Type) (_ : ∀ α, Finite (X α))
      (r : ∀ α, X α × X α → X α × X α) (B : SolutionBundle Y X r)
      (hbij : ∀ α, Function.Bijective (r α)),
      Nontrivial Y ∧ (∀ α, Nontrivial (X α)) ∧ Nontrivial (Σ α, X α) ∧
        IsYBESolution (StrongSemilatticeSolution B) ∧
        (2 ∣ Finset.univ.lcm (fun α ↦ orderOf (Equiv.ofBijective (r α) (hbij α)))) ∧
        (StrongSemilatticeSolution B)^[3] ≠ StrongSemilatticeSolution B := by
  have hr : ∀ α : Bool, IsYBESolution (permFiberSol α) := by
    intro α
    cases α <;> exact SkewLeftBrace.isYBESolution_toBraidSolution
  have hbij : ∀ α : Bool, Function.Bijective (permFiberSol α) := by
    intro α
    cases α <;> exact SkewLeftBrace.bijective_toBraidSolution
  refine ⟨Bool, inferInstance, inferInstance, permFiberType, instFinitePermFiber,
    permFiberSol, permSolutionBundle, hbij, inferInstance, instNontrivialPermFiber,
    ⟨⟨⟨true, (0 : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))))⟩,
      ⟨false, (0 : TrivialSkewLeftBrace (ZMod 2))⟩,
      fun h ↦ Bool.noConfusion (congr_arg Sigma.fst h)⟩⟩,
    StrongSemilatticeSolution.isYBESolution permSolutionBundle hr, ?_, ?_⟩
  · refine StrongSemilatticeSolution.two_dvd_lcm_orderOf_of_skewLeftBrace permSolutionBundle hbij
      ⟨true, TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance,
        inferInstance, ⟨SolEquiv.refl _⟩⟩
  · intro heq
    let s₁ : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))) :=
      TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1))
    let s₂ : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))) :=
      TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 1 2))
    have h := congr_fun heq (⟨true, s₁⟩, ⟨true, s₂⟩)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      permBundle_true_apply, permBundle_true_apply, permBundle_true_apply] at h
    have hfst : (permFiberSol true (permFiberSol true (permFiberSol true (s₁, s₂)))).1 =
        (permFiberSol true (s₁, s₂)).1 := by
      simpa only [Prod.mk.eta] using eq_of_heq (Sigma.mk.inj (congr_arg Prod.fst h)).2
    dsimp only [permFiberSol] at hfst
    rw [trivialPerm_toBraidSolution_apply, trivialPerm_toBraidSolution_apply,
      trivialPerm_toBraidSolution_apply] at hfst
    have hneq : (Equiv.swap (0 : Fin 3) 1) 0 = (Equiv.swap (1 : Fin 3) 2) 0 := by
      have h0 := Additive.ofMul.injective (congr_arg TrivialSkewLeftBrace.toAdd hfst)
      have h0' :
          ((Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ *
            Equiv.swap 1 2 *
            ((Equiv.swap 1 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2) =
          Equiv.swap 0 1 := by decide
      have h1 : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 := h0'.symm.trans h0
      exact congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h1
    revert hneq
    decide

/-- Sharpness witness for `YangBaxter.StrongSemilatticeSolution.iterate_cubic_of_involutive`:
the constant bundle over `Bool` with involutive fiber `(ZMod 2, Prod.swap)` satisfies $R^3 = R$,
while $R^2 \ne R$ and $R$ is not bijective. -/
theorem exists_nontrivial_involutive_strongSemilatticeSolution :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (X : Y → Type)
      (r : ∀ α, X α × X α → X α × X α) (B : SolutionBundle Y X r),
      Nontrivial Y ∧ Nontrivial (Σ α, X α) ∧
        (∀ α, IsInvolutiveYBESolution (r α)) ∧
        IsYBESolution (StrongSemilatticeSolution B) ∧
        (StrongSemilatticeSolution B)^[3] = StrongSemilatticeSolution B ∧
        (StrongSemilatticeSolution B)^[2] ≠ StrongSemilatticeSolution B ∧
        ¬ Function.Bijective (StrongSemilatticeSolution B) := by
  let B := SolutionBundle.const Bool (ZMod 2) (Prod.swap : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
  refine ⟨Bool, inferInstance, fun _ ↦ ZMod 2, fun _ ↦ Prod.swap, B,
    inferInstance, ⟨⟨⟨true, 0⟩, ⟨false, 0⟩, by decide⟩⟩,
    fun _ ↦ isInvolutiveYBESolution_swap,
    StrongSemilatticeSolution.isYBESolution B (fun _ ↦ isYBESolution_swap),
    StrongSemilatticeSolution.iterate_cubic_of_involutive B (fun _ ↦ isInvolutiveYBESolution_swap),
    ?_, ?_⟩
  · intro h2
    have h := congr_fun h2 (⟨true, (0 : ZMod 2)⟩, ⟨true, (1 : ZMod 2)⟩)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      strongSemilatticeSolution_apply, B, SolutionBundle.const_map, Prod.swap_prod_mk] at h
    have h01 := congr_arg (fun q : (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) ↦ q.1.2) h
    revert h01
    decide
  · intro hbij
    have h := hbij.1 (a₁ := (⟨true, (0 : ZMod 2)⟩, ⟨false, (0 : ZMod 2)⟩))
      (a₂ := (⟨false, (0 : ZMod 2)⟩, ⟨false, (0 : ZMod 2)⟩)) (by
      simp only [strongSemilatticeSolution_apply, B, SolutionBundle.const_map]; decide)
    have ht : (true : Bool) = false := congr_arg (fun q ↦ q.1.1) h
    exact Bool.noConfusion ht

/-- Negative witness: if a fiber solution fails `YangBaxter.IsYBESolution`, then the constant
strong semilattice solution fails `YangBaxter.IsYBESolution` on `Bool` and `ZMod 2`. -/
theorem exists_nontrivial_not_isYBESolution_strongSemilatticeSolution :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (X : Y → Type)
      (r : ∀ α, X α × X α → X α × X α) (B : SolutionBundle Y X r),
      Nontrivial Y ∧ Nontrivial (Σ α, X α) ∧ ¬ IsYBESolution (StrongSemilatticeSolution B) := by
  obtain ⟨r₀, hr₀⟩ := @exists_not_isYBESolution (ZMod 2) inferInstance
  let B := SolutionBundle.const Bool (ZMod 2) r₀
  refine ⟨Bool, inferInstance, fun _ ↦ ZMod 2, fun _ ↦ r₀, B,
    inferInstance, ⟨⟨⟨true, 0⟩, ⟨false, 0⟩, by decide⟩⟩, fun h ↦ hr₀ ?_⟩
  rw [isYBESolution_iff_forall] at h ⊢
  intro x y z
  have h1 := h ⟨true, x⟩ ⟨true, y⟩ ⟨true, z⟩
  simp only [map12_apply, map23_apply, strongSemilatticeSolution_apply, B,
    SolutionBundle.const_map, inf_idem] at h1
  have hf1 : (r₀ ((r₀ (x, y)).1, (r₀ ((r₀ (x, y)).2, z)).1)).1 =
      (r₀ (x, (r₀ (y, z)).1)).1 :=
    congr_arg (fun t : (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) ↦
      t.1.2) h1
  have hf2 : (r₀ ((r₀ (x, y)).1, (r₀ ((r₀ (x, y)).2, z)).1)).2 =
      (r₀ ((r₀ (x, (r₀ (y, z)).1)).2, (r₀ (y, z)).2)).1 :=
    congr_arg (fun t : (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) ↦
      t.2.1.2) h1
  have hf3 : (r₀ ((r₀ (x, y)).2, z)).2 =
      (r₀ ((r₀ (x, (r₀ (y, z)).1)).2, (r₀ (y, z)).2)).2 :=
    congr_arg (fun t : (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) × (Σ _ : Bool, ZMod 2) ↦
      t.2.2.2) h1
  simp only [map12_apply, map23_apply]
  exact Prod.ext hf1 (Prod.ext hf2 hf3)

end Witnesses

end YangBaxter
