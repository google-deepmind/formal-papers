module

public import PaperLib.Computability.ComputableAnalysis.RepresentedSpace
public import PaperLib.Computability.Weihrauch.Problem.Basic
public import PaperLib.Computability.Weihrauch.Problem.Defs

import PaperLib.Computability.ComputableAnalysis.Continuity

/-!
# Partial Realizers and Computable Weihrauch Reducibility

This module develops partial-operator realizers, computable Weihrauch and strong Weihrauch
reducibility on canonical `Weihrauch.Problem` (`PaperLib.Computability.Weihrauch.Problem`),
pointwise reduction criteria, boldface unification with `Weihrauch.Problem.WeihrauchLe`, and the
preorder and equivalence laws:

- Partial-operator realizers `Weihrauch.Problem.IsPartialRealizer` on `Weihrauch.Problem`,
  compatibility with `Problem.ofPFun` and `Problem.ofFun`, Axiom-of-Choice realizer existence
  (`Weihrauch.Problem.exists_partialRealizer`, `Weihrauch.Problem.exists_partialRealizer_dom`),
  and single-point overrides (`Weihrauch.Problem.IsPartialRealizer.exists_override`).
- Universe-polymorphic computable `WeihrauchReducible`, `StrongWeihrauchReducible`,
  `WeihrauchEquiv`, `StrongWeihrauchEquiv`, and `WeihrauchStrictLt`.
- Exact pointwise criteria (`weihrauchReducible_iff_pointwise`,
  `strongWeihrauchReducible_iff_pointwise`), characterizations of `Weihrauch.Problem.WeihrauchLe`
  via Type-2 continuous partial operators (`weihrauchLe_iff_pointwise_isType2Continuous`,
  `weihrauchLe_iff_exists_isType2Continuous`, `WeihrauchReducible.weihrauchLe`), and
  preorder/equivalence laws.

## Main declarations

- `Weihrauch.Problem.IsPartialRealizer`, `Weihrauch.Problem.isPartialRealizer_ofPFun_iff`,
  `Weihrauch.Problem.isPartialRealizer_ofFun_iff`, `Weihrauch.Problem.exists_partialRealizer`,
  `Weihrauch.Problem.exists_partialRealizer_dom`,
  `Weihrauch.Problem.IsPartialRealizer.exists_override`.
- `Computability.WeihrauchReducible`, `Computability.StrongWeihrauchReducible`,
  `Computability.WeihrauchEquiv`, `Computability.StrongWeihrauchEquiv`,
  `Computability.WeihrauchStrictLt`.
- `Computability.weihrauchReducible_iff_pointwise`,
  `Computability.strongWeihrauchReducible_iff_pointwise`,
  `Computability.weihrauchLe_iff_pointwise_isType2Continuous`,
  `Computability.weihrauchLe_iff_exists_isType2Continuous`,
  `Computability.StrongWeihrauchReducible.weihrauchReducible`,
  `Computability.WeihrauchReducible.weihrauchLe`,
  `Computability.StrongWeihrauchReducible.refl`, `Computability.StrongWeihrauchReducible.trans`,
  `Computability.WeihrauchReducible.refl`, `Computability.WeihrauchReducible.trans`.
-/

@[expose] public section

/-! ### Partial-operator realizers on `Weihrauch.Problem` -/

namespace Weihrauch.Problem

open Computability

section PartialRealizers

variable {X Y : Type*}

/-- A partial stream operator $F : (\mathbb{N} \to \mathbb{N}) \rightharpoonup
(\mathbb{N} \to \mathbb{N})$ partially realizes a multi-valued computational problem $f$
($F \vdash f$) if for every $\rho_X$-name $p$ of $x \in \mathrm{dom}(f)$, $F(p)$ converges to a
$\rho_Y$-name $q$ of some $y \in f(x)$. -/
def IsPartialRealizer (f : Problem X Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
    ∃ q ∈ F p, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x

/-- Definitional equality for `Weihrauch.Problem.IsPartialRealizer`. -/
theorem isPartialRealizer_def (f : Problem X Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    f.IsPartialRealizer F = ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
      ∃ q ∈ F p, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := by rfl

/-- Unfolded characterization of `Weihrauch.Problem.IsPartialRealizer`. -/
@[simp, grind =] theorem isPartialRealizer_iff {f : Problem X Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    f.IsPartialRealizer F ↔ ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
      ∃ q ∈ F p, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := Iff.rfl

/-- Partial realizers of `Problem.ofPFun δX δY g` coincide with single-valued
`Computability.IsRealizer`. -/
theorem isPartialRealizer_ofPFun_iff {δX : Representation X} {δY : Representation Y} {g : X →. Y}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    (ofPFun δX δY g).IsPartialRealizer F ↔ Computability.IsRealizer δX δY g F := by
  rw [isPartialRealizer_iff, Computability.isRealizer_iff]
  refine ⟨fun h p x y hxp hyg ↦ ?_, fun h p x hxp ⟨y, hyg⟩ ↦ ?_⟩
  · obtain ⟨q, hqp, y', hy'q, hy'g⟩ := h hxp ⟨y, hyg⟩
    exact ⟨q, hqp, Part.mem_unique hyg hy'g ▸ hy'q⟩
  · obtain ⟨q, hqp, hyq⟩ := h hxp hyg; exact ⟨q, hqp, y, hyq, hyg⟩

/-- Partial realizers of `Problem.ofFun δX δY g` coincide with realizers of `(g : X →. Y)`. -/
theorem isPartialRealizer_ofFun_iff {δX : Representation X} {δY : Representation Y} {g : X → Y}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    (ofFun δX δY g).IsPartialRealizer F ↔ Computability.IsRealizer δX δY (g : X →. Y) F := by
  rw [isPartialRealizer_iff, Computability.isRealizer_lift_iff]
  refine ⟨fun h p x hxp ↦ ?_, fun h p x hxp _ ↦ ?_⟩
  · obtain ⟨q, hqp, y, hyq, rfl⟩ := h hxp ⟨g x, rfl⟩; exact ⟨q, hqp, hyq⟩
  · obtain ⟨q, hqp, hgx⟩ := h hxp; exact ⟨q, hqp, g x, hgx, rfl⟩

/-- By the Axiom of Choice and surjectivity of `f.ρY`, every problem `f` admits a partial realizer
with exact domain `{p | ∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty}`. -/
theorem exists_partialRealizer_dom (f : Problem X Y) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), f.IsPartialRealizer F ∧
      ∀ p : ℕ → ℕ, (F p).Dom ↔ ∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty := by
  classical
  have hex : ∀ (p : ℕ → ℕ), (∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty) →
      ∃ q : ℕ → ℕ, ∀ x ∈ f.ρX p, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := by
    rintro p ⟨x₀, hx₀, y₀, hy₀⟩
    obtain ⟨q, hq⟩ := f.ρY.exists_mem y₀
    exact ⟨q, fun x hx ↦ ⟨y₀, hq, Part.mem_unique hx₀ hx ▸ hy₀⟩⟩
  refine ⟨fun p ↦ ⟨∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty, fun h ↦ (hex p h).choose⟩,
    isPartialRealizer_iff.mpr fun p x hxp hne ↦ ?_, fun _ ↦ Iff.rfl⟩
  have hdom : ∃ x' ∈ f.ρX p, (f.toMultifunction x').Nonempty := ⟨x, hxp, hne⟩
  exact ⟨(hex p hdom).choose, ⟨hdom, rfl⟩, (hex p hdom).choose_spec x hxp⟩

/-- Every multi-valued computational problem admits at least one set-theoretic partial realizer. -/
theorem exists_partialRealizer (f : Problem X Y) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), f.IsPartialRealizer F :=
  let ⟨F, hF, _⟩ := f.exists_partialRealizer_dom; ⟨F, hF⟩

/-- Overriding a partial realizer `F` at a single stream `p₀` with a valid output stream `r` for
`x₀` produces a partial realizer `F'` agreeing with `Part.some r` at `p₀`. -/
theorem IsPartialRealizer.exists_override {f : Problem X Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : f.IsPartialRealizer F) {p₀ r : ℕ → ℕ} {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ f.ρX p₀)
    (hyr : y₀ ∈ f.ρY r) (hy₀ : y₀ ∈ f.toMultifunction x₀) :
    ∃ F' : (ℕ → ℕ) →. (ℕ → ℕ), f.IsPartialRealizer F' ∧ F' p₀ = Part.some r := by
  classical
  refine ⟨fun p ↦ if p = p₀ then Part.some r else F p,
    isPartialRealizer_iff.mpr fun p x hxp hne ↦ ?_, by simp⟩
  by_cases hp : p = p₀
  · subst hp; exact ⟨r, by simp, y₀, hyr, Part.mem_unique hx₀ hxp ▸ hy₀⟩
  · obtain ⟨q, hqp, y, hyq, hyx⟩ := hF hxp hne
    exact ⟨q, by simpa [hp] using hqp, y, hyq, hyx⟩

end PartialRealizers

end Weihrauch.Problem

/-! ### Computable Weihrauch and strong Weihrauch reducibility -/

namespace Computability

open Weihrauch

section Reducibility

/-- Weihrauch reducibility ($f \le_{\mathrm{W}} g$): there exist Type-2 computable partial operators
$H, K$ on Baire space such that whenever $G \vdash g$, the operator
$p \mapsto K(\langle p, G(H(p)) \rangle)$ partially realizes $f$. -/
def WeihrauchReducible {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
    ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
      f.IsPartialRealizer (fun p ↦ (H p).bind fun hp ↦ (G hp).bind fun r ↦ K (pairStream p r))

/-- Definitional equality for `WeihrauchReducible`. -/
theorem weihrauchReducible_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    WeihrauchReducible f g =
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
          f.IsPartialRealizer
            (fun p ↦ (H p).bind fun hp ↦ (G hp).bind fun r ↦ K (pairStream p r)) := by rfl

/-- Unfolded characterization of `WeihrauchReducible`. -/
@[simp, grind =] theorem weihrauchReducible_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible f g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
          f.IsPartialRealizer
            (fun p ↦ (H p).bind fun hp ↦ (G hp).bind fun r ↦ K (pairStream p r)) := Iff.rfl

/-- Strong Weihrauch reducibility ($f \le_{\mathrm{sW}} g$): there exist Type-2 computable partial
operators $H, K$ on Baire space such that whenever $G \vdash g$, the composite $K \circ G \circ H$
partially realizes $f$ without direct access to the original input stream $p$. -/
def StrongWeihrauchReducible {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
    ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
      f.IsPartialRealizer (fun p ↦ (H p).bind fun hp ↦ (G hp).bind K)

/-- Definitional equality for `StrongWeihrauchReducible`. -/
theorem strongWeihrauchReducible_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    StrongWeihrauchReducible f g =
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
          f.IsPartialRealizer (fun p ↦ (H p).bind fun hp ↦ (G hp).bind K) := by rfl

/-- Unfolded characterization of `StrongWeihrauchReducible`. -/
@[simp, grind =] theorem strongWeihrauchReducible_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchReducible f g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
          f.IsPartialRealizer (fun p ↦ (H p).bind fun hp ↦ (G hp).bind K) := Iff.rfl

/-- Weihrauch equivalence ($f \equiv_{\mathrm{W}} g$): mutual Weihrauch reducibility. -/
def WeihrauchEquiv {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  WeihrauchReducible f g ∧ WeihrauchReducible g f

/-- Definitional equality for `WeihrauchEquiv`. -/
theorem weihrauchEquiv_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    WeihrauchEquiv f g = (WeihrauchReducible f g ∧ WeihrauchReducible g f) := by rfl

/-- Unfolded characterization of `WeihrauchEquiv`. -/
@[simp, grind =] theorem weihrauchEquiv_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchEquiv f g ↔ WeihrauchReducible f g ∧ WeihrauchReducible g f := Iff.rfl

/-- Strong Weihrauch equivalence ($f \equiv_{\mathrm{sW}} g$): mutual strong Weihrauch reducibility.
-/
def StrongWeihrauchEquiv {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  StrongWeihrauchReducible f g ∧ StrongWeihrauchReducible g f

/-- Definitional equality for `StrongWeihrauchEquiv`. -/
theorem strongWeihrauchEquiv_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    StrongWeihrauchEquiv f g = (StrongWeihrauchReducible f g ∧ StrongWeihrauchReducible g f) :=
  by rfl

/-- Unfolded characterization of `StrongWeihrauchEquiv`. -/
@[simp, grind =] theorem strongWeihrauchEquiv_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchEquiv f g ↔ StrongWeihrauchReducible f g ∧ StrongWeihrauchReducible g f :=
  Iff.rfl

/-- Strict Weihrauch reducibility ($f <_{\mathrm{W}} g$): $f \le_{\mathrm{W}} g$ and
$g \not\le_{\mathrm{W}} f$. -/
def WeihrauchStrictLt {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  WeihrauchReducible f g ∧ ¬ WeihrauchReducible g f

/-- Definitional equality for `WeihrauchStrictLt`. -/
theorem weihrauchStrictLt_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    WeihrauchStrictLt f g = (WeihrauchReducible f g ∧ ¬ WeihrauchReducible g f) := by rfl

/-- Unfolded characterization of `WeihrauchStrictLt`. -/
@[simp, grind =] theorem weihrauchStrictLt_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchStrictLt f g ↔ WeihrauchReducible f g ∧ ¬ WeihrauchReducible g f := Iff.rfl

end Reducibility

/-! ### Pointwise reduction criteria, boldface unification, and preorder laws -/

section PointwiseAndPreorder

private lemma realizer_forward_iff_pointwise {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} {H : (ℕ → ℕ) →. (ℕ → ℕ)}
    {post : (ℕ → ℕ) → (ℕ → ℕ) → Part (ℕ → ℕ)} :
    (∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
      f.IsPartialRealizer (fun p ↦ (H p).bind fun hp ↦ (G hp).bind (post p))) ↔
      ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
        ∃ hp ∈ H p, ∃ u ∈ g.ρX hp, (g.toMultifunction u).Nonempty ∧
          ∀ ⦃r : ℕ → ℕ⦄ ⦃v : V⦄, v ∈ g.ρY r → v ∈ g.toMultifunction u →
            ∃ q ∈ post p r, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := by
  refine ⟨fun h p x hxp hne ↦ ?_, fun h G hG p x hxp hne ↦ ?_⟩
  · obtain ⟨G₀, hG₀, hdom₀⟩ := g.exists_partialRealizer_dom
    obtain ⟨q₀, hmem₀, -⟩ := h G₀ hG₀ hxp hne
    obtain ⟨hp, hhp, hr_bind⟩ := Part.mem_bind_iff.mp hmem₀
    obtain ⟨r₀, hr₀, -⟩ := Part.mem_bind_iff.mp hr_bind
    obtain ⟨u, hup, hgu⟩ := (hdom₀ hp).mp (Part.dom_iff_mem.mpr ⟨r₀, hr₀⟩)
    refine ⟨hp, hhp, u, hup, hgu, fun r v hvr hvu ↦ ?_⟩
    obtain ⟨G_r, hG_r, hG_r_eq⟩ := hG₀.exists_override hup hvr hvu
    obtain ⟨q, hmem_r, y, hyq, hyx⟩ := h G_r hG_r hxp hne
    obtain ⟨hp', hhp', hr'_bind⟩ := Part.mem_bind_iff.mp hmem_r
    obtain ⟨r', hr', hq_post⟩ := Part.mem_bind_iff.mp hr'_bind
    have heq_hp : hp' = hp := Part.mem_unique hhp' hhp; subst heq_hp
    rw [hG_r_eq, Part.mem_some_iff] at hr'; subst hr'
    exact ⟨q, hq_post, y, hyq, hyx⟩
  · obtain ⟨hp, hhp, u, hup, hgu, hpost⟩ := h hxp hne
    obtain ⟨r, hr, v, hvr, hvu⟩ := hG hup hgu
    obtain ⟨q, hq, y, hyq, hyx⟩ := hpost hvr hvu
    exact ⟨q, Part.mem_bind_iff.mpr ⟨hp, hhp, Part.mem_bind_iff.mpr ⟨r, hr, hq⟩⟩, y, hyq, hyx⟩

/-- Exact pointwise characterization of Weihrauch reducibility $f \le_{\mathrm{W}} g$. -/
theorem weihrauchReducible_iff_pointwise {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible f g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
          ∃ hp ∈ H p, ∃ u ∈ g.ρX hp, (g.toMultifunction u).Nonempty ∧
            ∀ ⦃r : ℕ → ℕ⦄ ⦃v : V⦄, v ∈ g.ρY r → v ∈ g.toMultifunction u →
              ∃ q ∈ K (pairStream p r), ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x :=
  weihrauchReducible_iff.trans <| exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ realizer_forward_iff_pointwise

/-- Exact pointwise characterization of strong Weihrauch reducibility $f \le_{\mathrm{sW}} g$. -/
theorem strongWeihrauchReducible_iff_pointwise {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchReducible f g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable H ∧ IsType2Computable K ∧
        ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
          ∃ hp ∈ H p, ∃ u ∈ g.ρX hp, (g.toMultifunction u).Nonempty ∧
            ∀ ⦃r : ℕ → ℕ⦄ ⦃v : V⦄, v ∈ g.ρY r → v ∈ g.toMultifunction u →
              ∃ q ∈ K r, ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x :=
  strongWeihrauchReducible_iff.trans <| exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ realizer_forward_iff_pointwise

/-- Exact pointwise Type-2 continuous characterization of boldface continuous Weihrauch
reducibility `Weihrauch.Problem.WeihrauchLe`. -/
theorem weihrauchLe_iff_pointwise_isType2Continuous {X Y Z W : Type*}
    {f : Problem X Y} {g : Problem Z W} :
    f.WeihrauchLe g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous H ∧ IsType2Continuous K ∧
        ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ f.ρX p → (f.toMultifunction x).Nonempty →
          ∃ hp ∈ H p, ∃ z ∈ g.ρX hp, (g.toMultifunction z).Nonempty ∧
            ∀ ⦃r : ℕ → ℕ⦄ ⦃w : W⦄, w ∈ g.ρY r → w ∈ g.toMultifunction z →
              ∃ q ∈ K (pairStream p r), ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := by
  refine ⟨fun ⟨K₀, H₀, hK₀_cont, hK₀_dom, hH₀_cont, hpt⟩ ↦ ?_,
    fun ⟨H, K, hH, hK, hpt⟩ ↦ ?_⟩
  · obtain ⟨φH, hφH, hH_ext⟩ := exists_isPrefixMonotone_extending_continuous
      (continuousOn_iff_continuous_domRestrict.mp hK₀_cont)
    obtain ⟨φK, hφK, hK_ext⟩ := exists_isPrefixMonotone_extending_continuous
      (continuousOn_iff_continuous_domRestrict.mp hH₀_cont)
    refine ⟨evalWordMachine φH, evalWordMachine φK,
      isType2Continuous_iff.mpr ⟨φH, hφH, rfl⟩,
      isType2Continuous_iff.mpr ⟨φK, hφK, rfl⟩, fun p x hxp hne ↦ ?_⟩
    have hp_dom : p ∈ f.realizerDom := ⟨x, hxp, hne⟩
    obtain ⟨z, hzp, hgz⟩ := hK₀_dom p hp_dom
    refine ⟨K₀ p, hH_ext ⟨p, hp_dom⟩, z, hzp, hgz, fun r w hwr hwz ↦ ?_⟩
    have hs_dom : pairStream p r ∈ f.postDom g K₀ := by
      refine ⟨by simpa using hp_dom, z, w, ?_, ?_, hwz⟩
      · simpa using hzp
      · rw [oddSubseq_pairStream]; exact hwr
    obtain ⟨y, hyx, hyq⟩ := hpt p x z r w hxp hne hzp hwr hwz
    rw [← pairStream_eq_interleaveSeq p r] at hyq
    exact ⟨H₀ (pairStream p r), hK_ext ⟨pairStream p r, hs_dom⟩, y, hyq, hyx⟩
  · classical
    have hH_dom : ∀ u ∈ f.realizerDom, (H u).Dom := fun u ⟨x, hxu, hne⟩ ↦ by
      obtain ⟨hp, hhp, -⟩ := hpt hxu hne
      exact Part.dom_iff_mem.mpr ⟨hp, hhp⟩
    let K₀ : (ℕ → ℕ) → (ℕ → ℕ) :=
      fun u ↦ if hu : u ∈ f.realizerDom then (H u).get (hH_dom u hu) else fun _ ↦ 0
    have hK₀_mem : ∀ u (hu : u ∈ f.realizerDom), K₀ u ∈ H u := fun u hu ↦ by
      dsimp only [K₀]; rw [dite_eq_left hu]; exact Part.get_mem (hH_dom u hu)
    have hK₀_cont : ContinuousOn K₀ f.realizerDom := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hres : f.realizerDom.domRestrict K₀ =
          fun u : f.realizerDom ↦ (H u.val).get (hH_dom u.val u.property) :=
        funext fun u ↦ by dsimp [Set.domRestrict, K₀]; exact dite_eq_left u.property
      rw [hres]
      exact hH.continuous_dom.comp
          (continuous_subtypeVal.subtype_mk fun u ↦ hH_dom u.val u.property)
    have hK₀_dom : ∀ u ∈ f.realizerDom, K₀ u ∈ g.realizerDom := fun u hu ↦ by
      obtain ⟨x, hxu, hne⟩ := hu
      obtain ⟨hp, hhp, z, hzp, hgz, -⟩ := hpt hxu hne
      have heq : K₀ u = hp := Part.mem_unique (hK₀_mem u ⟨x, hxu, hne⟩) hhp
      exact ⟨z, heq.symm ▸ hzp, hgz⟩
    have hK_dom : ∀ s ∈ f.postDom g K₀, (K s).Dom := fun s hs ↦ by
      obtain ⟨hs_dom, z, w, hz, hv, hw⟩ := hs
      obtain ⟨x, hx, hne⟩ := hs_dom
      obtain ⟨hp, hhp, z', hz', -, hKpt⟩ := hpt hx hne
      have hhp_eq : hp = K₀ (evenSubseq s) :=
        Part.mem_unique hhp (hK₀_mem (evenSubseq s) ⟨x, hx, hne⟩)
      have hz_eq : z' = z := Part.mem_unique (hhp_eq ▸ hz') hz
      obtain ⟨q, hq, -⟩ := hKpt hv (hz_eq.symm ▸ hw)
      rw [pairStream_eq_interleaveSeq, interleaveSeq_evenSubseq_oddSubseq] at hq
      exact Part.dom_iff_mem.mpr ⟨q, hq⟩
    let H₀ : (ℕ → ℕ) → (ℕ → ℕ) :=
      fun s ↦ if hs : s ∈ f.postDom g K₀ then (K s).get (hK_dom s hs) else fun _ ↦ 0
    have hH₀_mem : ∀ s (hs : s ∈ f.postDom g K₀), H₀ s ∈ K s := fun s hs ↦ by
      dsimp only [H₀]; rw [dite_eq_left hs]; exact Part.get_mem (hK_dom s hs)
    have hH₀_cont : ContinuousOn H₀ (f.postDom g K₀) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hres : (f.postDom g K₀).domRestrict H₀ =
          fun s : f.postDom g K₀ ↦ (K s.val).get (hK_dom s.val s.property) :=
        funext fun s ↦ by dsimp [Set.domRestrict, H₀]; exact dite_eq_left s.property
      rw [hres]
      exact hK.continuous_dom.comp
          (continuous_subtypeVal.subtype_mk fun s ↦ hK_dom s.val s.property)
    refine ⟨K₀, H₀, hK₀_cont, hK₀_dom, hH₀_cont, fun u x z v w hu hx hz hv hw ↦ ?_⟩
    have hu_dom : u ∈ f.realizerDom := ⟨x, hu, hx⟩
    have hs_dom : interleaveSeq u v ∈ f.postDom g K₀ :=
      ⟨by simpa using hu_dom, z, w, by simpa using hz, by simpa using hv, hw⟩
    obtain ⟨hp, hhp, z', hz', -, hKpt⟩ := hpt hu hx
    have hhp_eq : hp = K₀ u := Part.mem_unique hhp (hK₀_mem u hu_dom)
    have hz_eq : z' = z := Part.mem_unique (hhp_eq ▸ hz') hz
    obtain ⟨q, hq, y, hyq, hyx⟩ := hKpt hv (hz_eq.symm ▸ hw)
    rw [pairStream_eq_interleaveSeq u v] at hq
    have hq_eq : H₀ (interleaveSeq u v) = q :=
      Part.mem_unique (hH₀_mem (interleaveSeq u v) hs_dom) hq
    exact ⟨y, hyx, hq_eq.symm ▸ hyq⟩

/-- Realizer-transformer characterization of boldface continuous Weihrauch reducibility
`Weihrauch.Problem.WeihrauchLe` via Type-2 continuous partial operators. -/
theorem weihrauchLe_iff_exists_isType2Continuous {X Y Z W : Type*}
    {f : Problem X Y} {g : Problem Z W} :
    f.WeihrauchLe g ↔
      ∃ H K : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous H ∧ IsType2Continuous K ∧
        ∀ G : (ℕ → ℕ) →. (ℕ → ℕ), g.IsPartialRealizer G →
          f.IsPartialRealizer
            (fun p ↦ (H p).bind fun hp ↦ (G hp).bind fun r ↦ K (pairStream p r)) :=
  weihrauchLe_iff_pointwise_isType2Continuous.trans <|
    exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ realizer_forward_iff_pointwise.symm

/-- Strong Weihrauch reducibility implies Weihrauch reducibility. -/
theorem StrongWeihrauchReducible.weihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : StrongWeihrauchReducible f g) :
    WeihrauchReducible f g := by
  obtain ⟨H, K, hH, hK, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp h
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨H, fun pr ↦ (Part.some (sndStream pr)).bind K, hH, hK.comp isType2Computable_sndStream,
      fun p x hxp hne ↦ ?_⟩
  obtain ⟨hp, hhp, u, hup, hgu, hKpt⟩ := hpt hxp hne
  refine ⟨hp, hhp, u, hup, hgu, fun r v hvr hvu ↦ ?_⟩
  obtain ⟨q, hq, y, hyq, hyx⟩ := hKpt hvr hvu
  exact ⟨q, Part.mem_bind_iff.mpr ⟨r, by simp, hq⟩, y, hyq, hyx⟩

/-- Strong Weihrauch equivalence implies Weihrauch equivalence. -/
theorem StrongWeihrauchEquiv.weihrauchEquiv {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : StrongWeihrauchEquiv f g) :
    WeihrauchEquiv f g := ⟨h.1.weihrauchReducible, h.2.weihrauchReducible⟩

/-- Computable Weihrauch reducibility implies boldface continuous Weihrauch reducibility
`Weihrauch.Problem.WeihrauchLe`. -/
theorem WeihrauchReducible.weihrauchLe {X Y Z W : Type*}
    {f : Problem X Y} {g : Problem Z W} (h : WeihrauchReducible f g) :
    f.WeihrauchLe g :=
  weihrauchLe_iff_exists_isType2Continuous.mpr <|
    let ⟨H, K, hH, hK, hreal⟩ := h
    ⟨H, K, hH.isType2Continuous, hK.isType2Continuous, hreal⟩

private def weihrauchPostComp (H₁ K₁ K₂ : (ℕ → ℕ) →. (ℕ → ℕ)) : (ℕ → ℕ) →. (ℕ → ℕ) :=
  let inner : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun ps ↦ ((Part.some (fstStream ps)).bind H₁).bind fun hp₁ ↦
      (Part.some (sndStream ps)).map fun s ↦ pairStream hp₁ s
  fun ps ↦ ((Part.some (fstStream ps)).bind fun p ↦
    ((inner ps).bind K₂).map fun r ↦ pairStream p r).bind K₁

private lemma mem_weihrauchPostComp {H₁ K₁ K₂ : (ℕ → ℕ) →. (ℕ → ℕ)}
    {p hp₁ s r q : ℕ → ℕ} (hhp₁ : hp₁ ∈ H₁ p) (hr : r ∈ K₂ (pairStream hp₁ s))
    (hq : q ∈ K₁ (pairStream p r)) :
    q ∈ weihrauchPostComp H₁ K₁ K₂ (pairStream p s) := by
  refine Part.mem_bind_iff.mpr ⟨pairStream p r, ?_, hq⟩
  refine Part.mem_bind_iff.mpr ⟨p, by simp, (Part.mem_map_iff _).mpr ⟨r, ?_, rfl⟩⟩
  refine Part.mem_bind_iff.mpr ⟨pairStream hp₁ s, ?_, hr⟩
  exact Part.mem_bind_iff.mpr ⟨hp₁, Part.mem_bind_iff.mpr ⟨p, by simp, hhp₁⟩,
    (Part.mem_map_iff _).mpr ⟨s, by simp, rfl⟩⟩

/-- Strong Weihrauch reducibility is reflexive. -/
@[refl] theorem StrongWeihrauchReducible.refl {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible f f :=
  strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p x hxp hne ↦ ⟨p, Part.mem_some p, x, hxp, hne,
        fun r y hyr hyx ↦ ⟨r, Part.mem_some r, y, hyr, hyx⟩⟩⟩

/-- Strong Weihrauch reducibility is transitive. -/
theorem StrongWeihrauchReducible.trans {X Y U V W Z : Type*}
    {f : Problem X Y} {g : Problem U V} {h : Problem W Z}
    (hfg : StrongWeihrauchReducible f g) (hgh : StrongWeihrauchReducible g h) :
    StrongWeihrauchReducible f h := by
  obtain ⟨H₁, K₁, hcH₁, hcK₁, hpt₁⟩ := strongWeihrauchReducible_iff_pointwise.mp hfg
  obtain ⟨H₂, K₂, hcH₂, hcK₂, hpt₂⟩ := strongWeihrauchReducible_iff_pointwise.mp hgh
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ (H₁ p).bind H₂, fun s ↦ (K₂ s).bind K₁, hcH₂.comp hcH₁, hcK₁.comp hcK₂,
      fun p x hxp hne ↦ ?_⟩
  obtain ⟨hp₁, hhp₁, u, hup, hgu, hK₁⟩ := hpt₁ hxp hne
  obtain ⟨hp₂, hhp₂, w₀, hwp, hhw, hK₂⟩ := hpt₂ hup hgu
  refine ⟨hp₂, Part.mem_bind_iff.mpr ⟨hp₁, hhp₁, hhp₂⟩, w₀, hwp, hhw, fun s z hzs hzw ↦ ?_⟩
  obtain ⟨r, hr, v, hvr, hvu⟩ := hK₂ hzs hzw
  obtain ⟨q, hq, y, hyq, hyx⟩ := hK₁ hvr hvu
  exact ⟨q, Part.mem_bind_iff.mpr ⟨r, hr, hq⟩, y, hyq, hyx⟩

/-- Weihrauch reducibility is reflexive. -/
@[refl] theorem WeihrauchReducible.refl {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible f f := (StrongWeihrauchReducible.refl f).weihrauchReducible

/-- Weihrauch reducibility is transitive. -/
theorem WeihrauchReducible.trans {X Y U V W Z : Type*}
    {f : Problem X Y} {g : Problem U V} {h : Problem W Z}
    (hfg : WeihrauchReducible f g) (hgh : WeihrauchReducible g h) :
    WeihrauchReducible f h := by
  obtain ⟨H₁, K₁, hcH₁, hcK₁, hpt₁⟩ := weihrauchReducible_iff_pointwise.mp hfg
  obtain ⟨H₂, K₂, hcH₂, hcK₂, hpt₂⟩ := weihrauchReducible_iff_pointwise.mp hgh
  have hcInner := (hcH₁.comp isType2Computable_fstStream).pair isType2Computable_sndStream
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ (H₁ p).bind H₂, weihrauchPostComp H₁ K₁ K₂, hcH₂.comp hcH₁,
      hcK₁.comp (isType2Computable_fstStream.pair (hcK₂.comp hcInner)),
      fun p x hxp hne ↦ ?_⟩
  obtain ⟨hp₁, hhp₁, u, hup, hgu, hK₁⟩ := hpt₁ hxp hne
  obtain ⟨hp₂, hhp₂, w₀, hwp, hhw, hK₂⟩ := hpt₂ hup hgu
  refine ⟨hp₂, Part.mem_bind_iff.mpr ⟨hp₁, hhp₁, hhp₂⟩, w₀, hwp, hhw, fun s z hzs hzw ↦ ?_⟩
  obtain ⟨r, hr, v, hvr, hvu⟩ := hK₂ hzs hzw
  obtain ⟨q, hq, y, hyq, hyx⟩ := hK₁ hvr hvu
  exact ⟨q, mem_weihrauchPostComp hhp₁ hr hq, y, hyq, hyx⟩

/-- Weihrauch equivalence is reflexive. -/
@[refl] theorem WeihrauchEquiv.refl {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv f f := ⟨WeihrauchReducible.refl f, WeihrauchReducible.refl f⟩

/-- Weihrauch equivalence is symmetric. -/
@[symm] theorem WeihrauchEquiv.symm {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : WeihrauchEquiv f g) : WeihrauchEquiv g f :=
  ⟨h.2, h.1⟩

/-- Weihrauch equivalence is transitive. -/
theorem WeihrauchEquiv.trans {X Y U V W Z : Type*}
    {f : Problem X Y} {g : Problem U V} {h : Problem W Z}
    (hfg : WeihrauchEquiv f g) (hgh : WeihrauchEquiv g h) : WeihrauchEquiv f h :=
  ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Strong Weihrauch equivalence is reflexive. -/
@[refl] theorem StrongWeihrauchEquiv.refl {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchEquiv f f :=
  ⟨StrongWeihrauchReducible.refl f, StrongWeihrauchReducible.refl f⟩

/-- Strong Weihrauch equivalence is symmetric. -/
@[symm] theorem StrongWeihrauchEquiv.symm {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : StrongWeihrauchEquiv f g) :
    StrongWeihrauchEquiv g f := ⟨h.2, h.1⟩

/-- Strong Weihrauch equivalence is transitive. -/
theorem StrongWeihrauchEquiv.trans {X Y U V W Z : Type*}
    {f : Problem X Y} {g : Problem U V} {h : Problem W Z}
    (hfg : StrongWeihrauchEquiv f g) (hgh : StrongWeihrauchEquiv g h) :
    StrongWeihrauchEquiv f h := ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

end PointwiseAndPreorder

end Computability
