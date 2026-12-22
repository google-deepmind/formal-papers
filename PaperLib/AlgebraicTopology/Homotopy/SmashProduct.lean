module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspensionAdjunction

/-!
# Point-Set Smash Products, Iterated Suspensions, and Smash Powers

Point-set smash products `TauCeti.SmashProduct X x₀ Y y₀` (`X ∧ Y`), Hausdorff closed collapses
(`t2Space_quotient_collapse_closed`), `CompactSpace` and `T2Space` instances, canonical pointed
homeomorphisms (symmetry, `S⁰` units, associativity, suspension compatibility, wedge
distributivity), iterated reduced suspensions `TauCeti.IterReducedSuspension`, and smash powers
`TauCeti.SmashPow`.
-/

public section
noncomputable section
open Function Set Topology Topology.Homotopy unitInterval
universe u v w
namespace TauCeti

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

private def homeoOfMaps {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : A ≃ₜ B :=
  ⟨⟨f, g, hl, hr⟩, f.continuous, g.continuous⟩

private theorem homeoOfMaps_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) (a : A) :
    homeoOfMaps f g hl hr a = f a := rfl

private theorem homeoOfMaps_symm_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) (b : B) :
    (homeoOfMaps f g hl hr).symm b = g b := rfl

private theorem homeo_refl_apply {A : Type*} [TopologicalSpace A] (a : A) :
    Homeomorph.refl A a = a := rfl

private def flipC {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B × A, C)) : C(A × B, C) := f.comp ContinuousMap.prodSwap

private theorem flipC_apply {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(B × A, C)) (a : A) (b : B) : flipC f (a, b) = f (b, a) := rfl

/-! ### 1. Hausdorff quotients by collapsing a closed subset -/
private theorem preimage_image_quot_mk {X : Type*} {O : Set X} {s : Setoid X}
    (hsat : ∀ x y, x ∈ O → s x y → y ∈ O) : Quotient.mk s ⁻¹' (Quotient.mk s '' O) = O := by
  ext x; simp only [mem_preimage, mem_image, Quotient.eq]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hsat y x hy hyx, fun hx ↦ ⟨x, hx, s.refl x⟩⟩

private theorem t2Space_quotient_of_collapse_separated {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) {s : Setoid X} (hs : ∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A))
    (hsep : ∀ p ∉ A, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ p ∈ V ∧ Disjoint U V) :
    T2Space (Quotient s) := by
  rw [t2Space_iff]; intro z₁ z₂ hne
  obtain ⟨p₁, rfl⟩ := Quotient.mk_surjective z₁; obtain ⟨p₂, rfl⟩ := Quotient.mk_surjective z₂
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  have sat_d {O : Set X} (hd : Disjoint O A) := preimage_image_quot_mk (s := s) fun x y hx hxy ↦
    ((hs x y).mp hxy).elim (fun h ↦ h ▸ hx) fun ⟨hxA, _⟩ ↦ (hd.le_bot ⟨hx, hxA⟩).elim
  have sat_s {O : Set X} (hsub : A ⊆ O) := preimage_image_quot_mk (s := s) fun x y hx hxy ↦
    ((hs x y).mp hxy).elim (fun h ↦ h ▸ hx) fun ⟨_, hyA⟩ ↦ hsub hyA
  have sep {O₁ O₂ : Set X} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
      (h₁ : Quotient.mk s ⁻¹' (Quotient.mk s '' O₁) = O₁)
      (h₂ : Quotient.mk s ⁻¹' (Quotient.mk s '' O₂) = O₂)
      (hp₁ : p₁ ∈ O₁) (hp₂ : p₂ ∈ O₂) (hd : Disjoint O₁ O₂) :
      ∃ u v, IsOpen u ∧ IsOpen v ∧ Quotient.mk s p₁ ∈ u ∧ Quotient.mk s p₂ ∈ v ∧ Disjoint u v :=
    ⟨Quotient.mk s '' O₁, Quotient.mk s '' O₂, by rwa [← hq.isOpen_preimage, h₁],
      by rwa [← hq.isOpen_preimage, h₂], ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, by
        rw [Set.disjoint_left]; intro z hz₁ hz₂; obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
        exact Set.disjoint_left.mp hd (by rwa [← h₁]) (by rwa [← h₂])⟩
  by_cases hp₁ : p₁ ∈ A
  · obtain ⟨U, V, hU, hV, hAU, hp₂V, hd⟩ :=
      hsep p₂ fun h ↦ hne (Quotient.sound ((hs p₁ p₂).mpr (.inr ⟨hp₁, h⟩)))
    exact sep hU hV (sat_s hAU) (sat_d (hd.symm.mono_right hAU)) (hAU hp₁) hp₂V hd
  · by_cases hp₂ : p₂ ∈ A
    · obtain ⟨U, V, hU, hV, hAU, hp₁V, hd⟩ := hsep p₁ hp₁
      exact sep hV hU (sat_d (hd.symm.mono_right hAU)) (sat_s hAU) hp₁V (hAU hp₂) hd.symm
    · obtain ⟨V₁, V₂, hV₁, hV₂, hp₁V₁, hp₂V₂, hd⟩ :=
        t2_separation (fun h ↦ hne (congrArg (Quotient.mk s) h))
      exact sep (hV₁.sdiff hA) (hV₂.sdiff hA) (sat_d disjoint_sdiff_left)
        (sat_d disjoint_sdiff_left) ⟨hp₁V₁, hp₁⟩ ⟨hp₂V₂, hp₂⟩ (hd.mono sdiff_subset sdiff_subset)

/-- Collapsing a closed subset `A` of a `T3Space` (in particular, any compact Hausdorff space)
to a single point yields a Hausdorff quotient space. -/
theorem t2Space_quotient_collapse_closed {X : Type*} [TopologicalSpace X] [T3Space X]
    {A : Set X} (hA : IsClosed A) {s : Setoid X}
    (hs : ∀ x y, s x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) : T2Space (Quotient s) := by
  refine t2Space_quotient_of_collapse_separated hA hs fun p hp ↦ ?_
  obtain ⟨s₁, hs₁, s₂, hs₂, hd⟩ := Filter.disjoint_iff.mp (RegularSpace.regular hA hp)
  obtain ⟨U, hU, hAU, hUs₁⟩ := mem_nhdsSet_iff_exists.mp hs₁
  obtain ⟨V, hVs₂, hV, hpV⟩ := mem_nhds_iff.mp hs₂
  exact ⟨U, V, hU, hV, hAU, hpV, hd.mono hUs₁ hVs₂⟩

/-! ### 2. Smash product: definition, universal properties, and functoriality -/
/-- The equivalence relation on `X × Y` collapsing `({x₀} × Y) ∪ (X × {y₀})` to a single point. -/
def SmashProduct.setoid (X : Type u) (x₀ : X) (Y : Type v) (y₀ : Y) : Setoid (X × Y) where
  r p q := p = q ∨ ((p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀))
  iseqv := { refl _ := .inl rfl
             symm := by rintro p q (rfl | ⟨hp, hq⟩); exacts [.inl rfl, .inr ⟨hq, hp⟩]
             trans := by rintro p q r (rfl | ⟨hp, hq⟩) (rfl | ⟨hq', hr⟩)
                         exacts [.inl rfl, .inr ⟨hq', hr⟩, .inr ⟨hp, hq⟩, .inr ⟨hp, hr⟩] }

/-- Explicit characterization of `SmashProduct.setoid`. -/
theorem SmashProduct.setoid_iff {X : Type u} {Y : Type v} {x₀ : X} {y₀ : Y} {p q : X × Y} :
    (SmashProduct.setoid X x₀ Y y₀) p q ↔
      p = q ∨ ((p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)) := Iff.rfl

/-- The smash product `X ∧ Y` of pointed types `(X, x₀)` and `(Y, y₀)`. -/
def SmashProduct (X : Type u) (x₀ : X) (Y : Type v) (y₀ : Y) : Type max u v :=
  Quotient (SmashProduct.setoid X x₀ Y y₀)

namespace SmashProduct

/-- Canonical basepoint `⋆_{X ∧ Y}` of `SmashProduct X x₀ Y y₀`. -/
def basepoint {X : Type u} {Y : Type v} (x₀ : X) (y₀ : Y) : SmashProduct X x₀ Y y₀ :=
  Quotient.mk (setoid X x₀ Y y₀) (x₀, y₀)

instance instInhabited {X : Type u} {Y : Type v} (x₀ : X) (y₀ : Y) :
    Inhabited (SmashProduct X x₀ Y y₀) := ⟨basepoint x₀ y₀⟩

@[no_expose] instance instTopologicalSpace (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] (y₀ : Y) : TopologicalSpace (SmashProduct X x₀ Y y₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid X x₀ Y y₀)))

section Basic
variable {W X Y Z X' Y' : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace X'] [TopologicalSpace Y']
  {x₀ : X} {y₀ : Y} {z₀ : Z} {x₀' : X'} {y₀' : Y'}

/-- Canonical quotient map `q_{X ∧ Y} : C(X × Y, SmashProduct X x₀ Y y₀)`. -/
def mk (x₀ : X) (y₀ : Y) : C(X × Y, SmashProduct X x₀ Y y₀) :=
  ⟨Quotient.mk (setoid X x₀ Y y₀), continuous_quot_mk⟩

@[simp] theorem isQuotientMap_mk (x₀ : X) (y₀ : Y) : IsQuotientMap (mk x₀ y₀) :=
  isQuotientMap_quot_mk

theorem mk_surjective (x₀ : X) (y₀ : Y) : Surjective (mk x₀ y₀) := Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {p q : X × Y} :
    mk x₀ y₀ p = mk x₀ y₀ q ↔ p = q ∨ ((p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)) :=
  Quotient.eq (r := setoid X x₀ Y y₀)

@[simp, grind =] theorem mk_basepoint_left (x₀ : X) (y₀ : Y) (y : Y) :
    mk x₀ y₀ (x₀, y) = basepoint x₀ y₀ := mk_eq_mk_iff.mpr (.inr ⟨.inl rfl, .inl rfl⟩)

@[simp, grind =] theorem mk_basepoint_right (x₀ : X) (y₀ : Y) (x : X) :
    mk x₀ y₀ (x, y₀) = basepoint x₀ y₀ := mk_eq_mk_iff.mpr (.inr ⟨.inr rfl, .inl rfl⟩)

@[simp, grind =] theorem mk_eq_basepoint_iff {x : X} {y : Y} :
    mk x₀ y₀ (x, y) = basepoint x₀ y₀ ↔ x = x₀ ∨ y = y₀ := by
  change mk x₀ y₀ (x, y) = mk x₀ y₀ (x₀, y₀) ↔ _; rw [mk_eq_mk_iff]
  simp only [Prod.mk.injEq, true_or, and_true]; exact ⟨fun h ↦ h.elim (.inl ∘ And.left) id, .inr⟩

/-- Induction principle for points of `SmashProduct X x₀ Y y₀`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : SmashProduct X x₀ Y y₀ → Prop}
    (hmk : ∀ p : X × Y, motive (mk x₀ y₀ p)) (s : SmashProduct X x₀ Y y₀) : motive s :=
  Quotient.ind hmk s

/-- Universal property of `SmashProduct X x₀ Y y₀`. -/
def lift (g : C(X × Y, Z)) (z₀ : Z) (hx : ∀ y, g (x₀, y) = z₀) (hy : ∀ x, g (x, y₀) = z₀) :
    C(SmashProduct X x₀ Y y₀, Z) :=
  ⟨Quotient.lift g fun p q hpq ↦ by
      have hv (r : X × Y) (hr : r.1 = x₀ ∨ r.2 = y₀) : g r = z₀ :=
        hr.elim (fun h ↦ by rw [show r = (x₀, r.2) from Prod.ext h rfl, hx])
          (fun h ↦ by rw [show r = (r.1, y₀) from Prod.ext rfl h, hy])
      rcases hpq with rfl | ⟨hp, hq⟩; exacts [rfl, (hv p hp).trans (hv q hq).symm],
    Continuous.quotient_lift g.continuous _⟩

@[simp, grind =] theorem lift_mk (g : C(X × Y, Z)) (z₀ : Z)
    (hx : ∀ y, g (x₀, y) = z₀) (hy : ∀ x, g (x, y₀) = z₀) (p : X × Y) :
    lift (x₀ := x₀) (y₀ := y₀) g z₀ hx hy (mk x₀ y₀ p) = g p := by rw [lift, mk]; rfl

@[simp, grind =] theorem lift_basepoint (g : C(X × Y, Z)) (z₀ : Z)
    (hx : ∀ y, g (x₀, y) = z₀) (hy : ∀ x, g (x, y₀) = z₀) :
    lift (x₀ := x₀) (y₀ := y₀) g z₀ hx hy (basepoint x₀ y₀) = z₀ := by
  rw [← mk_basepoint_left x₀ y₀ y₀, lift_mk, hx]

/-- Extensionality for continuous maps out of `SmashProduct X x₀ Y y₀`. -/
@[ext] theorem hom_ext {F G : C(SmashProduct X x₀ Y y₀, Z)}
    (hmk : ∀ p : X × Y, F (mk x₀ y₀ p) = G (mk x₀ y₀ p)) : F = G :=
  ContinuousMap.ext fun s ↦ by induction s with | hmk p => exact hmk p

/-- Universal property for maps out of `W × SmashProduct X x₀ Y y₀` when `W` is locally compact. -/
def liftProd [LocallyCompactSpace W] (H : C(W × (X × Y), Z)) (g : C(W, Z))
    (hx : ∀ w y, H (w, (x₀, y)) = g w) (hy : ∀ w x, H (w, (x, y₀)) = g w) :
    C(W × SmashProduct X x₀ Y y₀, Z) :=
  (ContinuousMap.uncurry (lift (x₀ := x₀) (y₀ := y₀) ((H.comp ContinuousMap.prodSwap).curry) g
    (fun y ↦ ContinuousMap.ext fun w ↦ hx w y)
    (fun x ↦ ContinuousMap.ext fun w ↦ hy w x))).comp ContinuousMap.prodSwap

@[simp, grind =] theorem liftProd_mk [LocallyCompactSpace W] (H : C(W × (X × Y), Z)) (g : C(W, Z))
    (hx : ∀ w y, H (w, (x₀, y)) = g w) (hy : ∀ w x, H (w, (x, y₀)) = g w) (w : W) (p : X × Y) :
    liftProd (x₀ := x₀) (y₀ := y₀) H g hx hy (w, mk x₀ y₀ p) = H (w, p) := by rw [liftProd]; simp

@[simp, grind =] theorem liftProd_basepoint [LocallyCompactSpace W] (H : C(W × (X × Y), Z))
    (g : C(W, Z)) (hx : ∀ w y, H (w, (x₀, y)) = g w) (hy : ∀ w x, H (w, (x, y₀)) = g w) (w : W) :
    liftProd (x₀ := x₀) (y₀ := y₀) H g hx hy (w, basepoint x₀ y₀) = g w := by
  rw [← mk_basepoint_left x₀ y₀ y₀, liftProd_mk, hx]

/-- Bifunctorial smash product map `f ∧ g : C(X ∧ Y, X' ∧ Y')`. -/
def map (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') :
    C(SmashProduct X x₀ Y y₀, SmashProduct X' x₀' Y' y₀') :=
  lift (x₀ := x₀) (y₀ := y₀) ((mk x₀' y₀').comp (ContinuousMap.prodMap f g)) (basepoint x₀' y₀')
    (fun _ ↦ by simp [hf]) (fun _ ↦ by simp [hg])

@[simp, grind =] theorem map_mk (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀')
    (x : X) (y : Y) : map f hf g hg (mk x₀ y₀ (x, y)) = mk x₀' y₀' (f x, g y) := by
  rw [map, lift_mk]; rfl

@[simp, grind =] theorem map_basepoint (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y'))
    (hg : g y₀ = y₀') : map f hf g hg (basepoint x₀ y₀) = basepoint x₀' y₀' := by
  rw [map, lift_basepoint]

@[simp, grind =] theorem map_id (x₀ : X) (y₀ : Y) :
    map (ContinuousMap.id X) (ContinuousMap.id_apply x₀)
      (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) = .id _ :=
  hom_ext fun ⟨_, _⟩ ↦ by rw [map_mk]; rfl

@[simp, grind =] theorem map_comp {X'' Y'' : Type*} [TopologicalSpace X''] [TopologicalSpace Y'']
    {x₀'' : X''} {y₀'' : Y''} (f₂ : C(X', X'')) (hf₂ : f₂ x₀' = x₀'') (g₂ : C(Y', Y''))
    (hg₂ : g₂ y₀' = y₀'') (f₁ : C(X, X')) (hf₁ : f₁ x₀ = x₀') (g₁ : C(Y, Y')) (hg₁ : g₁ y₀ = y₀') :
    (map f₂ hf₂ g₂ hg₂).comp (map f₁ hf₁ g₁ hg₁) =
      map (f₂.comp f₁) ((ContinuousMap.comp_apply f₂ f₁ x₀).trans ((congrArg f₂ hf₁).trans hf₂))
        (g₂.comp g₁) ((ContinuousMap.comp_apply g₂ g₁ y₀).trans ((congrArg g₂ hg₁).trans hg₂)) :=
  hom_ext fun ⟨_, _⟩ ↦ by simp

/-- Pointed-homotopic maps `f₀ ≃_* f₁` and `g₀ ≃_* g₁` induce pointed-homotopic smash maps. -/
theorem map_homotopicRel {f₀ f₁ : C(X, X')} (hf₀ : f₀ x₀ = x₀') (hf₁ : f₁ x₀ = x₀')
    (hf : f₀.HomotopicRel f₁ {x₀}) {g₀ g₁ : C(Y, Y')} (hg₀ : g₀ y₀ = y₀') (hg₁ : g₁ y₀ = y₀')
    (hg : g₀.HomotopicRel g₁ {y₀}) :
    (map f₀ hf₀ g₀ hg₀).HomotopicRel (map f₁ hf₁ g₁ hg₁) {basepoint x₀ y₀} := by
  obtain ⟨Hf⟩ := hf; obtain ⟨Hg⟩ := hg
  let K : C(I × (X × Y), SmashProduct X' x₀' Y' y₀') :=
    ⟨fun p ↦ mk x₀' y₀' (Hf (p.1, p.2.1), Hg (p.1, p.2.2)), by fun_prop⟩
  have hKx (t : I) (y : Y) : K (t, (x₀, y)) = ContinuousMap.const I (basepoint x₀' y₀') t := by
    simp [K, Hf.eq_fst t (mem_singleton x₀), hf₀]
  have hKy (t : I) (x : X) : K (t, (x, y₀)) = ContinuousMap.const I (basepoint x₀' y₀') t := by
    simp [K, Hg.eq_fst t (mem_singleton y₀), hg₀]
  refine ⟨{
    toContinuousMap := liftProd (x₀ := x₀) (y₀ := y₀) K
      (ContinuousMap.const I (basepoint x₀' y₀')) hKx hKy
    map_zero_left s := by
      induction s with | hmk p => rcases p with ⟨x, y⟩; simp [K, Hf.apply_zero x, Hg.apply_zero y]
    map_one_left s := by
      induction s with | hmk p => rcases p with ⟨x, y⟩; simp [K, Hf.apply_one x, Hg.apply_one y]
    prop' t s hs := by
      rw [mem_singleton_iff.mp hs]
      change liftProd (x₀ := x₀) (y₀ := y₀) K _ hKx hKy (t, basepoint x₀ y₀) = _; simp }⟩

/-- Congruence homeomorphism `X ∧ Y ≃ₜ X' ∧ Y'` induced by pointed homeomorphisms `eX` and `eY`. -/
def congrHomeomorph (eX : X ≃ₜ X') (heX : eX x₀ = x₀') (eY : Y ≃ₜ Y') (heY : eY y₀ = y₀') :
    SmashProduct X x₀ Y y₀ ≃ₜ SmashProduct X' x₀' Y' y₀' :=
  homeoOfMaps (map (toCMap eX) heX (toCMap eY) heY)
    (map (toCMap eX.symm) (eX.symm_apply_eq.mpr heX.symm)
      (toCMap eY.symm) (eY.symm_apply_eq.mpr heY.symm))
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [toCMap])
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [toCMap])

@[simp, grind =] theorem congrHomeomorph_mk (eX : X ≃ₜ X') (heX : eX x₀ = x₀')
    (eY : Y ≃ₜ Y') (heY : eY y₀ = y₀') (x : X) (y : Y) :
    congrHomeomorph eX heX eY heY (mk x₀ y₀ (x, y)) = mk x₀' y₀' (eX x, eY y) :=
  map_mk (toCMap eX) heX (toCMap eY) heY x y

@[simp, grind =] theorem congrHomeomorph_basepoint (eX : X ≃ₜ X') (heX : eX x₀ = x₀')
    (eY : Y ≃ₜ Y') (heY : eY y₀ = y₀') :
    congrHomeomorph eX heX eY heY (basepoint x₀ y₀) = basepoint x₀' y₀' :=
  map_basepoint (toCMap eX) heX (toCMap eY) heY
end Basic

/-! ### 3. Compactness, Hausdorffness, and nontriviality witnesses -/
/-- The smash product of two compact spaces is compact. -/
instance instCompactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] (x₀ : X)
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] (y₀ : Y) :
    CompactSpace (SmashProduct X x₀ Y y₀) :=
  ⟨by rw [← (mk_surjective x₀ y₀).range_eq]; exact isCompact_range (mk x₀ y₀).continuous⟩

/-- The smash product of two Hausdorff spaces is Hausdorff. -/
instance instT2Space {X : Type u} [TopologicalSpace X] [T2Space X] (x₀ : X)
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] (y₀ : Y) :
    T2Space (SmashProduct X x₀ Y y₀) := by
  let A : Set (X × Y) := ({x₀} ×ˢ (univ : Set Y)) ∪ ((univ : Set X) ×ˢ {y₀})
  have hA : IsClosed A :=
    (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton)
  have hmem (p : X × Y) : p ∈ A ↔ p.1 = x₀ ∨ p.2 = y₀ := by simp [A]
  exact t2Space_quotient_of_collapse_separated (s := setoid X x₀ Y y₀) hA
    (fun p q ↦ by simp only [setoid_iff, hmem]) fun ⟨x, y⟩ hp ↦ by
    obtain ⟨Ux, Ux0, hUx, hUx0, hxUx, hx0Ux0, hdX⟩ :=
      t2_separation (fun h ↦ hp ((hmem (x, y)).mpr (.inl h)))
    obtain ⟨Vy, Vy0, hVy, hVy0, hyVy, hy0Vy0, hdY⟩ :=
      t2_separation (fun h ↦ hp ((hmem (x, y)).mpr (.inr h)))
    refine ⟨(Ux0 ×ˢ univ) ∪ (univ ×ˢ Vy0), Ux ×ˢ Vy,
      (hUx0.prod isOpen_univ).union (isOpen_univ.prod hVy0), hUx.prod hVy, ?_, ⟨hxUx, hyVy⟩, ?_⟩
    · rintro ⟨x', y'⟩ hxy'; rcases (hmem (x', y')).mp hxy' with rfl | rfl
      exacts [.inl ⟨hx0Ux0, trivial⟩, .inr ⟨trivial, hy0Vy0⟩]
    · rw [Set.disjoint_left]; rintro ⟨x', y'⟩ (⟨hx', _⟩ | ⟨_, hy'⟩) ⟨hx'', hy''⟩
      exacts [Set.disjoint_left.mp hdX hx'' hx', Set.disjoint_left.mp hdY hy'' hy']

/-- The smash product of two nontrivial pointed types is nontrivial. -/
instance instNontrivial {X : Type u} [Nontrivial X] (x₀ : X) {Y : Type v} [Nontrivial Y] (y₀ : Y) :
    Nontrivial (SmashProduct X x₀ Y y₀) := by
  obtain ⟨x, hx⟩ := exists_ne x₀; obtain ⟨y, hy⟩ := exists_ne y₀
  refine ⟨⟨Quotient.mk (setoid X x₀ Y y₀) (x, y), basepoint x₀ y₀, fun h ↦ ?_⟩⟩
  rcases Quotient.exact h with hEq | ⟨hxy, _⟩; exacts [hx (congrArg Prod.fst hEq), hxy.elim hx hy]

/-- Concrete nontriviality witness: `S⁰ ∧ S⁰ = SmashProduct Bool false Bool false` is nontrivial. -/
theorem nontrivial_bool : Nontrivial (SmashProduct Bool false Bool false) := inferInstance

instance instSubsingletonLeft {X : Type u} [Subsingleton X] (x₀ : X) {Y : Type v} (y₀ : Y) :
    Subsingleton (SmashProduct X x₀ Y y₀) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
    Quotient.sound (.inr ⟨.inl (Subsingleton.elim p.1 x₀), .inl (Subsingleton.elim q.1 x₀)⟩)⟩

instance instSubsingletonRight {X : Type u} (x₀ : X) {Y : Type v} [Subsingleton Y] (y₀ : Y) :
    Subsingleton (SmashProduct X x₀ Y y₀) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
    Quotient.sound (.inr ⟨.inr (Subsingleton.elim p.2 y₀), .inr (Subsingleton.elim q.2 y₀)⟩)⟩
end SmashProduct

/-- The reduced suspension of a compact space is compact. -/
instance ReducedSuspension.instCompactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) : CompactSpace (ReducedSuspension X x₀) :=
  ⟨by rw [← (ReducedSuspension.mk_surjective x₀).range_eq]
      exact isCompact_range (ReducedSuspension.mk x₀).continuous⟩

/-- A finite wedge sum of compact spaces is compact. -/
instance WedgeSum.instCompactSpace {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] (x : ∀ i, X i) :
    CompactSpace (WedgeSum x) := by
  have hu : (univ : Set (WedgeSum x)) = {WedgeSum.base x} ∪ ⋃ i, range (WedgeSum.incl x i) := by
    ext w; simp only [mem_univ, mem_union, mem_singleton_iff, mem_iUnion, mem_range, true_iff]
    induction w using WedgeSum.ind with
    | base => exact .inl rfl
    | incl i y => exact .inr ⟨i, y, rfl⟩
  exact ⟨hu ▸ isCompact_singleton.union
    (isCompact_iUnion fun i ↦ isCompact_range (WedgeSum.incl x i).continuous)⟩

/-! ### 4. Canonical pointed homeomorphisms -/
/-- Congruence homeomorphism `⋁ᵢ Xᵢ ≃ₜ ⋁ᵢ Yᵢ` induced by a family of pointed homeomorphisms. -/
def WedgeSum.congrHomeomorph {ι : Type*} {F G : ι → Type*} [∀ i, TopologicalSpace (F i)]
    [∀ i, TopologicalSpace (G i)] {x : ∀ i, F i} {y : ∀ i, G i}
    (e : ∀ i, F i ≃ₜ G i) (he : ∀ i, e i (x i) = y i) : WedgeSum x ≃ₜ WedgeSum y :=
  homeoOfMaps
    (WedgeSum.lift (fun i ↦ (WedgeSum.incl y i).comp (toCMap (e i)))
      (WedgeSum.base y) (fun i ↦ by simp [toCMap, he i]))
    (WedgeSum.lift (fun i ↦ (WedgeSum.incl x i).comp (toCMap (e i).symm))
      (WedgeSum.base x) (fun i ↦ by simp [toCMap, (e i).symm_apply_eq.mpr (he i).symm]))
    (fun w ↦ by induction w using WedgeSum.ind <;> simp [toCMap])
    (fun w ↦ by induction w using WedgeSum.ind <;> simp [toCMap])

@[simp, grind =] theorem WedgeSum.congrHomeomorph_incl {ι : Type*} {F G : ι → Type*}
    [∀ i, TopologicalSpace (F i)] [∀ i, TopologicalSpace (G i)] {x : ∀ i, F i} {y : ∀ i, G i}
    (e : ∀ i, F i ≃ₜ G i) (he : ∀ i, e i (x i) = y i) (i : ι) (a : F i) :
    WedgeSum.congrHomeomorph e he (WedgeSum.incl x i a) = WedgeSum.incl y i (e i a) :=
  WedgeSum.lift_incl _ _ _ i a

@[simp, grind =] theorem WedgeSum.congrHomeomorph_base {ι : Type*} {F G : ι → Type*}
    [∀ i, TopologicalSpace (F i)] [∀ i, TopologicalSpace (G i)] {x : ∀ i, F i} {y : ∀ i, G i}
    (e : ∀ i, F i ≃ₜ G i) (he : ∀ i, e i (x i) = y i) :
    WedgeSum.congrHomeomorph e he (WedgeSum.base x) = WedgeSum.base y := WedgeSum.lift_base _ _ _

namespace ReducedSuspension
/-- Congruence homeomorphism `Σ X ≃ₜ Σ Y` induced by a pointed homeomorphism `e : X ≃ₜ Y`. -/
def congrHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (he : e x₀ = y₀) : ReducedSuspension X x₀ ≃ₜ ReducedSuspension Y y₀ :=
  homeoOfMaps (map (toCMap e) he) (map (toCMap e.symm) (e.symm_apply_eq.mpr he.symm))
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [toCMap])
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [toCMap])

@[simp, grind =] theorem congrHomeomorph_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) (t : I) (x : X) :
    congrHomeomorph e he (mk x₀ (t, x)) = mk y₀ (t, e x) := map_mk (toCMap e) he t x

@[simp, grind =] theorem congrHomeomorph_basepoint {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    congrHomeomorph e he (basepoint x₀) = basepoint y₀ := map_basepoint (toCMap e) he

private def wedgeToMap {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)] (x : ∀ i, F i) :
    C(ReducedSuspension (WedgeSum x) (WedgeSum.base x), WedgeSum (fun i ↦ basepoint (x i))) :=
  lift (x₀ := WedgeSum.base x)
    (WedgeSum.liftProd
      (fun i ↦ ⟨fun p : I × F i ↦ WedgeSum.incl (fun j ↦ basepoint (x j)) i (mk (x i) p),
        (WedgeSum.incl _ i).continuous.comp (mk (x i)).continuous⟩)
      (ContinuousMap.const I (WedgeSum.base _)) (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp))
    (WedgeSum.base _) (fun w ↦ by induction w using WedgeSum.ind <;> simp)
    (fun w ↦ by induction w using WedgeSum.ind <;> simp) (fun _ ↦ by simp)

private def wedgeInvMap {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)] (x : ∀ i, F i) :
    C(WedgeSum (fun i ↦ basepoint (x i)), ReducedSuspension (WedgeSum x) (WedgeSum.base x)) :=
  WedgeSum.lift (fun i ↦ map (WedgeSum.incl x i) (WedgeSum.incl_apply_self i))
    (basepoint (WedgeSum.base x)) (fun _ ↦ map_basepoint _ _)

private theorem wedgeToMap_mk {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (t : I) (i : ι) (a : F i) :
    wedgeToMap x (mk (WedgeSum.base x) (t, WedgeSum.incl x i a)) =
      WedgeSum.incl (fun j ↦ basepoint (x j)) i (mk (x i) (t, a)) := by
  rw [wedgeToMap, lift_mk, WedgeSum.liftProd_incl]; rfl

private theorem wedgeInvMap_mk {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (i : ι) (t : I) (a : F i) :
    wedgeInvMap x (WedgeSum.incl (fun j ↦ basepoint (x j)) i (mk (x i) (t, a))) =
      mk (WedgeSum.base x) (t, WedgeSum.incl x i a) := by
  rw [wedgeInvMap, WedgeSum.lift_incl, map_mk]

/-- Canonical pointed homeomorphism `Σ(⋁ᵢ Xᵢ) ≃ₜ ⋁ᵢ Σ Xᵢ` for an arbitrary family `(X i, x i)`. -/
def wedgeHomeomorph {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)] (x : ∀ i, F i) :
    ReducedSuspension (WedgeSum x) (WedgeSum.base x) ≃ₜ WedgeSum (fun i ↦ basepoint (x i)) :=
  homeoOfMaps (wedgeToMap x) (wedgeInvMap x)
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨_, w⟩; induction w using WedgeSum.ind with
        | base => rw [mk_basepoint, wedgeToMap, lift_basepoint, wedgeInvMap, WedgeSum.lift_base]
        | incl _ _ => rw [wedgeToMap_mk, wedgeInvMap_mk])
    (fun z ↦ by
      induction z using WedgeSum.ind with
      | base => rw [wedgeInvMap, WedgeSum.lift_base, wedgeToMap, lift_basepoint]
      | incl _ s =>
        induction s with | hmk p => rcases p with ⟨_, _⟩; rw [wedgeInvMap_mk, wedgeToMap_mk])

@[simp, grind =] theorem wedgeHomeomorph_mk_incl {ι : Type*} {F : ι → Type*}
    [∀ i, TopologicalSpace (F i)] (x : ∀ i, F i) (t : I) (i : ι) (a : F i) :
    wedgeHomeomorph x (mk (WedgeSum.base x) (t, WedgeSum.incl x i a)) =
      WedgeSum.incl (fun j ↦ basepoint (x j)) i (mk (x i) (t, a)) := wedgeToMap_mk x t i a

@[simp, grind =] theorem wedgeHomeomorph_basepoint {ι : Type*} {F : ι → Type*}
    [∀ i, TopologicalSpace (F i)] (x : ∀ i, F i) :
    wedgeHomeomorph x (basepoint (WedgeSum.base x)) = WedgeSum.base (fun j ↦ basepoint (x j)) := by
  rw [wedgeHomeomorph, homeoOfMaps_apply, wedgeToMap, lift_basepoint]
end ReducedSuspension

namespace SmashProduct
section Homeomorphs
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private def commMap (x₀ : X) (y₀ : Y) : C(SmashProduct X x₀ Y y₀, SmashProduct Y y₀ X x₀) :=
  lift (x₀ := x₀) (y₀ := y₀) ((mk y₀ x₀).comp ContinuousMap.prodSwap) (basepoint y₀ x₀)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

private theorem commMap_mk (x₀ : X) (y₀ : Y) (x : X) (y : Y) :
    commMap x₀ y₀ (mk x₀ y₀ (x, y)) = mk y₀ x₀ (y, x) := by rw [commMap, lift_mk]; rfl

/-- Canonical pointed symmetry homeomorphism `X ∧ Y ≃ₜ Y ∧ X`. -/
def commHomeomorph (x₀ : X) (y₀ : Y) : SmashProduct X x₀ Y y₀ ≃ₜ SmashProduct Y y₀ X x₀ :=
  homeoOfMaps (commMap x₀ y₀) (commMap y₀ x₀)
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; rw [commMap_mk, commMap_mk])
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; rw [commMap_mk, commMap_mk])

@[simp, grind =] theorem commHomeomorph_mk (x₀ : X) (y₀ : Y) (x : X) (y : Y) :
    commHomeomorph x₀ y₀ (mk x₀ y₀ (x, y)) = mk y₀ x₀ (y, x) := commMap_mk x₀ y₀ x y

@[simp, grind =] theorem commHomeomorph_basepoint (x₀ : X) (y₀ : Y) :
    commHomeomorph x₀ y₀ (basepoint x₀ y₀) = basepoint y₀ x₀ := by
  rw [commHomeomorph, homeoOfMaps_apply, commMap, lift_basepoint]

@[simp, grind =] theorem commHomeomorph_symm (x₀ : X) (y₀ : Y) :
    (commHomeomorph x₀ y₀).symm = commHomeomorph y₀ x₀ := by
  ext s; induction s with | hmk p =>
    rcases p with ⟨_, _⟩; exact (commMap_mk ..).trans (commMap_mk ..).symm

private def boolLeftMap (x₀ : X) : C(SmashProduct Bool false X x₀, X) :=
  lift (x₀ := false) (y₀ := x₀)
    ⟨fun p : Bool × X ↦ Bool.rec x₀ p.2 p.1, continuous_prod_of_discrete_left.mpr fun b ↦ by
        cases b; exacts [continuous_const, continuous_id]⟩
    x₀ (fun _ ↦ rfl) (fun b ↦ by cases b <;> rfl)

private theorem boolLeftMap_mk_true (x₀ x : X) : boolLeftMap x₀ (mk false x₀ (true, x)) = x := by
  rw [boolLeftMap, lift_mk]; rfl

/-- Left unit homeomorphism `S⁰ ∧ X ≃ₜ X` for `S⁰ = (Bool, false)`. -/
def boolLeftHomeomorph (x₀ : X) : SmashProduct Bool false X x₀ ≃ₜ X :=
  homeoOfMaps (boolLeftMap x₀)
    ⟨fun x ↦ mk false x₀ (true, x),
      (mk false x₀).continuous.comp (continuous_const.prodMk continuous_id)⟩
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨b, x⟩; cases b
        · rw [mk_basepoint_left, boolLeftMap, lift_basepoint]; exact mk_basepoint_right false x₀ _
        · exact congrArg (fun a ↦ mk false x₀ (true, a)) (boolLeftMap_mk_true x₀ x))
    (boolLeftMap_mk_true x₀)

@[simp, grind =] theorem boolLeftHomeomorph_mk_true (x₀ x : X) :
    boolLeftHomeomorph x₀ (mk false x₀ (true, x)) = x := boolLeftMap_mk_true x₀ x

@[simp, grind =] theorem boolLeftHomeomorph_basepoint (x₀ : X) :
    boolLeftHomeomorph x₀ (basepoint false x₀) = x₀ := by
  rw [boolLeftHomeomorph, homeoOfMaps_apply, boolLeftMap, lift_basepoint]

@[simp, grind =] theorem boolLeftHomeomorph_symm_apply (x₀ x : X) :
    (boolLeftHomeomorph x₀).symm x = mk false x₀ (true, x) := by
  rw [boolLeftHomeomorph, homeoOfMaps_symm_apply]; rfl

/-- Right unit homeomorphism `X ∧ S⁰ ≃ₜ X` for `S⁰ = (Bool, false)`. -/
def boolRightHomeomorph (x₀ : X) : SmashProduct X x₀ Bool false ≃ₜ X :=
  (commHomeomorph x₀ false).trans (boolLeftHomeomorph x₀)

@[simp, grind =] theorem boolRightHomeomorph_mk_true (x₀ x : X) :
    boolRightHomeomorph x₀ (mk x₀ false (x, true)) = x := by simp [boolRightHomeomorph]

@[simp, grind =] theorem boolRightHomeomorph_basepoint (x₀ : X) :
    boolRightHomeomorph x₀ (basepoint x₀ false) = x₀ := by simp [boolRightHomeomorph]

private theorem ulift_up_false :
    (Homeomorph.ulift : ULift.{u} Bool ≃ₜ Bool) (ULift.up false) = false := rfl

/-- Universe-lifted left unit homeomorphism `ULift S⁰ ∧ X ≃ₜ X`. -/
def uliftBoolLeftHomeomorph {A : Type u} [TopologicalSpace A] (a₀ : A) :
    SmashProduct (ULift.{u} Bool) (ULift.up false) A a₀ ≃ₜ A :=
  (congrHomeomorph (Homeomorph.ulift : ULift.{u} Bool ≃ₜ Bool) ulift_up_false
    (Homeomorph.refl A) (homeo_refl_apply a₀)).trans (boolLeftHomeomorph a₀)

@[simp, grind =] theorem uliftBoolLeftHomeomorph_basepoint {A : Type u} [TopologicalSpace A]
    (a₀ : A) : uliftBoolLeftHomeomorph a₀ (basepoint (ULift.up false) a₀) = a₀ := by
  simp [uliftBoolLeftHomeomorph]

/-- Universe-lifted right unit homeomorphism `X ∧ ULift S⁰ ≃ₜ X`. -/
def uliftBoolRightHomeomorph {A : Type u} [TopologicalSpace A] (a₀ : A) :
    SmashProduct A a₀ (ULift.{u} Bool) (ULift.up false) ≃ₜ A :=
  (commHomeomorph a₀ (ULift.up false)).trans (uliftBoolLeftHomeomorph a₀)

@[simp, grind =] theorem uliftBoolRightHomeomorph_basepoint {A : Type u} [TopologicalSpace A]
    (a₀ : A) : uliftBoolRightHomeomorph a₀ (basepoint a₀ (ULift.up false)) = a₀ := by
  simp [uliftBoolRightHomeomorph]

private def assocToMap [LocallyCompactSpace Z] (x₀ : X) (y₀ : Y) (z₀ : Z) :
    C(SmashProduct (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) Z z₀,
      SmashProduct X x₀ (SmashProduct Y y₀ Z z₀) (basepoint y₀ z₀)) :=
  lift (x₀ := basepoint x₀ y₀) (y₀ := z₀)
    (flipC (liftProd (x₀ := x₀) (y₀ := y₀)
      ⟨fun p : Z × (X × Y) ↦ mk x₀ (basepoint y₀ z₀) (p.2.1, mk y₀ z₀ (p.2.2, p.1)), by fun_prop⟩
      (ContinuousMap.const Z (basepoint x₀ (basepoint y₀ z₀)))
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)))
    (basepoint x₀ (basepoint y₀ z₀)) (fun _ ↦ by simp [flipC_apply])
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [flipC_apply])

private def assocInvMap [LocallyCompactSpace X] (x₀ : X) (y₀ : Y) (z₀ : Z) :
    C(SmashProduct X x₀ (SmashProduct Y y₀ Z z₀) (basepoint y₀ z₀),
      SmashProduct (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) Z z₀) :=
  lift (x₀ := x₀) (y₀ := basepoint y₀ z₀)
    (liftProd (x₀ := y₀) (y₀ := z₀)
      ⟨fun p : X × (Y × Z) ↦ mk (basepoint x₀ y₀) z₀ (mk x₀ y₀ (p.1, p.2.1), p.2.2), by fun_prop⟩
      (ContinuousMap.const X (basepoint (basepoint x₀ y₀) z₀))
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp))
    (basepoint (basepoint x₀ y₀) z₀)
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp) (fun _ ↦ by simp)

private theorem assocToMap_mk [LocallyCompactSpace Z] (x₀ : X) (y₀ : Y) (z₀ : Z)
    (x : X) (y : Y) (z : Z) :
    assocToMap x₀ y₀ z₀ (mk (basepoint x₀ y₀) z₀ (mk x₀ y₀ (x, y), z)) =
      mk x₀ (basepoint y₀ z₀) (x, mk y₀ z₀ (y, z)) := by
  rw [assocToMap, lift_mk, flipC_apply, liftProd_mk]; rfl

private theorem assocInvMap_mk [LocallyCompactSpace X] (x₀ : X) (y₀ : Y) (z₀ : Z)
    (x : X) (y : Y) (z : Z) :
    assocInvMap x₀ y₀ z₀ (mk x₀ (basepoint y₀ z₀) (x, mk y₀ z₀ (y, z))) =
      mk (basepoint x₀ y₀) z₀ (mk x₀ y₀ (x, y), z) := by rw [assocInvMap, lift_mk, liftProd_mk]; rfl

/-- Canonical pointed associativity homeomorphism `(X ∧ Y) ∧ Z ≃ₜ X ∧ (Y ∧ Z)` whenever `X` and
`Z` are locally compact (in particular, when `X, Y, Z` are compact Hausdorff). -/
def assocHomeomorph [LocallyCompactSpace X] [LocallyCompactSpace Z] (x₀ : X) (y₀ : Y) (z₀ : Z) :
    SmashProduct (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) Z z₀ ≃ₜ
      SmashProduct X x₀ (SmashProduct Y y₀ Z z₀) (basepoint y₀ z₀) :=
  homeoOfMaps (assocToMap x₀ y₀ z₀) (assocInvMap x₀ y₀ z₀)
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨u, _⟩
        induction u with | hmk q => rcases q with ⟨_, _⟩; rw [assocToMap_mk, assocInvMap_mk])
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨_, v⟩
        induction v with | hmk q => rcases q with ⟨_, _⟩; rw [assocInvMap_mk, assocToMap_mk])

@[simp, grind =] theorem assocHomeomorph_mk [LocallyCompactSpace X] [LocallyCompactSpace Z]
    (x₀ : X) (y₀ : Y) (z₀ : Z) (x : X) (y : Y) (z : Z) :
    assocHomeomorph x₀ y₀ z₀ (mk (basepoint x₀ y₀) z₀ (mk x₀ y₀ (x, y), z)) =
      mk x₀ (basepoint y₀ z₀) (x, mk y₀ z₀ (y, z)) := assocToMap_mk x₀ y₀ z₀ x y z

@[simp, grind =] theorem assocHomeomorph_basepoint [LocallyCompactSpace X] [LocallyCompactSpace Z]
    (x₀ : X) (y₀ : Y) (z₀ : Z) :
    assocHomeomorph x₀ y₀ z₀ (basepoint (basepoint x₀ y₀) z₀) =
      basepoint x₀ (basepoint y₀ z₀) := by
  rw [assocHomeomorph, homeoOfMaps_apply, assocToMap, lift_basepoint]

@[simp, grind =] theorem assocHomeomorph_symm_basepoint [LocallyCompactSpace X]
    [LocallyCompactSpace Z] (x₀ : X) (y₀ : Y) (z₀ : Z) :
    (assocHomeomorph x₀ y₀ z₀).symm (basepoint x₀ (basepoint y₀ z₀)) =
      basepoint (basepoint x₀ y₀) z₀ :=
  (assocHomeomorph x₀ y₀ z₀).symm_apply_eq.mpr (assocHomeomorph_basepoint x₀ y₀ z₀).symm

private def suspLeftToMap [LocallyCompactSpace Y] (x₀ : X) (y₀ : Y) :
    C(SmashProduct (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀,
      ReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀)) :=
  lift (x₀ := ReducedSuspension.basepoint x₀) (y₀ := y₀)
    (flipC (ReducedSuspension.liftProd (x₀ := x₀)
      ⟨fun p : Y × (I × X) ↦ ReducedSuspension.mk (basepoint x₀ y₀) (p.2.1, mk x₀ y₀ (p.2.2, p.1)),
        by fun_prop⟩
      (ContinuousMap.const Y (ReducedSuspension.basepoint (basepoint x₀ y₀)))
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)))
    (ReducedSuspension.basepoint (basepoint x₀ y₀)) (fun _ ↦ by simp [flipC_apply])
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp [flipC_apply])

private def suspLeftInvMap (x₀ : X) (y₀ : Y) :
    C(ReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀),
      SmashProduct (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀) :=
  ReducedSuspension.lift (x₀ := basepoint x₀ y₀)
    (liftProd (x₀ := x₀) (y₀ := y₀)
      ⟨fun p : I × (X × Y) ↦ mk (ReducedSuspension.basepoint x₀) y₀
        (ReducedSuspension.mk x₀ (p.1, p.2.1), p.2.2), by fun_prop⟩
      (ContinuousMap.const I (basepoint (ReducedSuspension.basepoint x₀) y₀))
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp))
    (basepoint (ReducedSuspension.basepoint x₀) y₀)
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp)
    (fun s ↦ by induction s with | hmk p => rcases p with ⟨_, _⟩; simp) (fun _ ↦ by simp)

private theorem suspLeftToMap_mk [LocallyCompactSpace Y] (x₀ : X) (y₀ : Y) (t : I) (x : X) (y : Y) :
    suspLeftToMap x₀ y₀
        (mk (ReducedSuspension.basepoint x₀) y₀ (ReducedSuspension.mk x₀ (t, x), y)) =
      ReducedSuspension.mk (basepoint x₀ y₀) (t, mk x₀ y₀ (x, y)) := by
  rw [suspLeftToMap, lift_mk, flipC_apply, ReducedSuspension.liftProd_mk]; rfl

private theorem suspLeftInvMap_mk (x₀ : X) (y₀ : Y) (t : I) (x : X) (y : Y) :
    suspLeftInvMap x₀ y₀ (ReducedSuspension.mk (basepoint x₀ y₀) (t, mk x₀ y₀ (x, y))) =
      mk (ReducedSuspension.basepoint x₀) y₀ (ReducedSuspension.mk x₀ (t, x), y) := by
  rw [suspLeftInvMap, ReducedSuspension.lift_mk, liftProd_mk]; rfl

/-- Canonical pointed homeomorphism `(Σ X) ∧ Y ≃ₜ Σ(X ∧ Y)` whenever `Y` is locally compact. -/
def reducedSuspensionLeftHomeomorph [LocallyCompactSpace Y] (x₀ : X) (y₀ : Y) :
    SmashProduct (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀ ≃ₜ
      ReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) :=
  homeoOfMaps (suspLeftToMap x₀ y₀) (suspLeftInvMap x₀ y₀)
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨u, _⟩
        induction u with | hmk q => rcases q with ⟨_, _⟩; rw [suspLeftToMap_mk, suspLeftInvMap_mk])
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨_, v⟩
        induction v with | hmk q => rcases q with ⟨_, _⟩; rw [suspLeftInvMap_mk, suspLeftToMap_mk])

@[simp, grind =] theorem reducedSuspensionLeftHomeomorph_mk [LocallyCompactSpace Y]
    (x₀ : X) (y₀ : Y) (t : I) (x : X) (y : Y) :
    reducedSuspensionLeftHomeomorph x₀ y₀
        (mk (ReducedSuspension.basepoint x₀) y₀ (ReducedSuspension.mk x₀ (t, x), y)) =
      ReducedSuspension.mk (basepoint x₀ y₀) (t, mk x₀ y₀ (x, y)) := suspLeftToMap_mk x₀ y₀ t x y

@[simp, grind =] theorem reducedSuspensionLeftHomeomorph_basepoint [LocallyCompactSpace Y]
    (x₀ : X) (y₀ : Y) :
    reducedSuspensionLeftHomeomorph x₀ y₀ (basepoint (ReducedSuspension.basepoint x₀) y₀) =
      ReducedSuspension.basepoint (basepoint x₀ y₀) := by
  rw [reducedSuspensionLeftHomeomorph, homeoOfMaps_apply, suspLeftToMap, lift_basepoint]

/-- Canonical pointed homeomorphism `X ∧ (Σ Y) ≃ₜ Σ(X ∧ Y)` whenever `X` is locally compact. -/
def reducedSuspensionRightHomeomorph [LocallyCompactSpace X] (x₀ : X) (y₀ : Y) :
    SmashProduct X x₀ (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) ≃ₜ
      ReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) :=
  ((commHomeomorph x₀ (ReducedSuspension.basepoint y₀)).trans
    (reducedSuspensionLeftHomeomorph y₀ x₀)).trans
    (ReducedSuspension.congrHomeomorph (commHomeomorph y₀ x₀) (commHomeomorph_basepoint y₀ x₀))

@[simp, grind =] theorem reducedSuspensionRightHomeomorph_mk [LocallyCompactSpace X]
    (x₀ : X) (y₀ : Y) (x : X) (t : I) (y : Y) :
    reducedSuspensionRightHomeomorph x₀ y₀
        (mk x₀ (ReducedSuspension.basepoint y₀) (x, ReducedSuspension.mk y₀ (t, y))) =
      ReducedSuspension.mk (basepoint x₀ y₀) (t, mk x₀ y₀ (x, y)) := by
  simp [reducedSuspensionRightHomeomorph]

@[simp, grind =] theorem reducedSuspensionRightHomeomorph_basepoint [LocallyCompactSpace X]
    (x₀ : X) (y₀ : Y) :
    reducedSuspensionRightHomeomorph x₀ y₀ (basepoint x₀ (ReducedSuspension.basepoint y₀)) =
      ReducedSuspension.basepoint (basepoint x₀ y₀) := by simp [reducedSuspensionRightHomeomorph]
end Homeomorphs

section WedgeHomeomorphs
variable {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)] {Y : Type*} [TopologicalSpace Y]

private def wedgeLeftToMap [LocallyCompactSpace Y] (x : ∀ i, F i) (y₀ : Y) :
    C(SmashProduct (WedgeSum x) (WedgeSum.base x) Y y₀, WedgeSum (fun i ↦ basepoint (x i) y₀)) :=
  lift (x₀ := WedgeSum.base x) (y₀ := y₀)
    (flipC (WedgeSum.liftProd
      (fun i ↦ ⟨fun p : Y × F i ↦
          WedgeSum.incl (fun j ↦ basepoint (x j) y₀) i (mk (x i) y₀ (p.2, p.1)), by fun_prop⟩)
      (ContinuousMap.const Y (WedgeSum.base _))
      (fun _ _ ↦ by rw [ContinuousMap.const_apply]; simp)))
    (WedgeSum.base _) (fun _ ↦ by simp [flipC_apply])
    (fun w ↦ by induction w using WedgeSum.ind <;> simp [flipC_apply])

private def wedgeLeftInvMap (x : ∀ i, F i) (y₀ : Y) :
    C(WedgeSum (fun i ↦ basepoint (x i) y₀), SmashProduct (WedgeSum x) (WedgeSum.base x) Y y₀) :=
  WedgeSum.lift
    (fun i ↦ map (WedgeSum.incl x i) (WedgeSum.incl_apply_self i)
      (ContinuousMap.id Y) (ContinuousMap.id_apply y₀))
    (basepoint (WedgeSum.base x) y₀) (fun _ ↦ map_basepoint _ _ _ _)

private theorem wedgeLeftToMap_mk [LocallyCompactSpace Y] (x : ∀ i, F i) (y₀ : Y) (i : ι)
    (a : F i) (y : Y) :
    wedgeLeftToMap x y₀ (mk (WedgeSum.base x) y₀ (WedgeSum.incl x i a, y)) =
      WedgeSum.incl (fun j ↦ basepoint (x j) y₀) i (mk (x i) y₀ (a, y)) := by
  rw [wedgeLeftToMap, lift_mk, flipC_apply, WedgeSum.liftProd_incl]; rfl

private theorem wedgeLeftInvMap_mk (x : ∀ i, F i) (y₀ : Y) (i : ι) (a : F i) (y : Y) :
    wedgeLeftInvMap x y₀ (WedgeSum.incl (fun j ↦ basepoint (x j) y₀) i (mk (x i) y₀ (a, y))) =
      mk (WedgeSum.base x) y₀ (WedgeSum.incl x i a, y) := by
  rw [wedgeLeftInvMap, WedgeSum.lift_incl, map_mk]; rfl

/-- Canonical pointed distributivity homeomorphism `(⋁ᵢ Xᵢ) ∧ Y ≃ₜ ⋁ᵢ (Xᵢ ∧ Y)` for an arbitrary
family `(X i, x i)` and any locally compact `(Y, y₀)`. -/
def wedgeLeftHomeomorph [LocallyCompactSpace Y] (x : ∀ i, F i) (y₀ : Y) :
    SmashProduct (WedgeSum x) (WedgeSum.base x) Y y₀ ≃ₜ
      WedgeSum (fun i ↦ basepoint (x i) y₀) :=
  homeoOfMaps (wedgeLeftToMap x y₀) (wedgeLeftInvMap x y₀)
    (fun s ↦ by
      induction s with | hmk p =>
        rcases p with ⟨w, _⟩; induction w using WedgeSum.ind with
        | base => rw [mk_basepoint_left, wedgeLeftToMap, lift_basepoint, wedgeLeftInvMap,
            WedgeSum.lift_base]
        | incl _ _ => rw [wedgeLeftToMap_mk, wedgeLeftInvMap_mk])
    (fun z ↦ by
      induction z using WedgeSum.ind with
      | base => rw [wedgeLeftInvMap, WedgeSum.lift_base, wedgeLeftToMap, lift_basepoint]
      | incl _ u =>
        induction u with | hmk p =>
          rcases p with ⟨_, _⟩; rw [wedgeLeftInvMap_mk, wedgeLeftToMap_mk])

@[simp, grind =] theorem wedgeLeftHomeomorph_mk_incl [LocallyCompactSpace Y] (x : ∀ i, F i) (y₀ : Y)
    (i : ι) (a : F i) (y : Y) :
    wedgeLeftHomeomorph x y₀ (mk (WedgeSum.base x) y₀ (WedgeSum.incl x i a, y)) =
      WedgeSum.incl (fun j ↦ basepoint (x j) y₀) i (mk (x i) y₀ (a, y)) :=
  wedgeLeftToMap_mk x y₀ i a y

@[simp, grind =] theorem wedgeLeftHomeomorph_basepoint [LocallyCompactSpace Y] (x : ∀ i, F i)
    (y₀ : Y) :
    wedgeLeftHomeomorph x y₀ (basepoint (WedgeSum.base x) y₀) =
      WedgeSum.base (fun j ↦ basepoint (x j) y₀) := by
  rw [wedgeLeftHomeomorph, homeoOfMaps_apply, wedgeLeftToMap, lift_basepoint]

/-- Canonical pointed distributivity homeomorphism `Y ∧ (⋁ᵢ Xᵢ) ≃ₜ ⋁ᵢ (Y ∧ Xᵢ)` for an arbitrary
family `(X i, x i)` and any locally compact `(Y, y₀)`. -/
def wedgeRightHomeomorph [LocallyCompactSpace Y] (y₀ : Y) (x : ∀ i, F i) :
    SmashProduct Y y₀ (WedgeSum x) (WedgeSum.base x) ≃ₜ
      WedgeSum (fun i ↦ basepoint y₀ (x i)) :=
  ((commHomeomorph y₀ (WedgeSum.base x)).trans (wedgeLeftHomeomorph x y₀)).trans
    (WedgeSum.congrHomeomorph (fun i ↦ commHomeomorph (x i) y₀)
      (fun i ↦ commHomeomorph_basepoint (x i) y₀))

@[simp, grind =] theorem wedgeRightHomeomorph_mk_incl [LocallyCompactSpace Y] (y₀ : Y)
    (x : ∀ i, F i) (y : Y) (i : ι) (a : F i) :
    wedgeRightHomeomorph y₀ x (mk y₀ (WedgeSum.base x) (y, WedgeSum.incl x i a)) =
      WedgeSum.incl (fun j ↦ basepoint y₀ (x j)) i (mk y₀ (x i) (y, a)) := by
  simp [wedgeRightHomeomorph]

@[simp, grind =] theorem wedgeRightHomeomorph_basepoint [LocallyCompactSpace Y] (y₀ : Y)
    (x : ∀ i, F i) :
    wedgeRightHomeomorph y₀ x (basepoint y₀ (WedgeSum.base x)) =
      WedgeSum.base (fun j ↦ basepoint y₀ (x j)) := by simp [wedgeRightHomeomorph]
end WedgeHomeomorphs
end SmashProduct

/-! ### 5. Iterated reduced suspensions -/

private def iterReducedSuspensionPair (X : Type u) (x₀ : X) : ℕ → Σ T : Type u, T
  | 0 => ⟨X, x₀⟩
  | n + 1 =>
    let p := iterReducedSuspensionPair X x₀ n
    ⟨ReducedSuspension p.1 p.2, ReducedSuspension.basepoint p.2⟩

/-- The `n`-fold iterated reduced suspension `Σⁿ(X, x₀)`, with `0 ↦ X` and `n + 1 ↦ Σ(Σⁿ X)`. -/
def IterReducedSuspension (X : Type u) (x₀ : X) (n : ℕ) : Type u :=
  (iterReducedSuspensionPair X x₀ n).1

namespace IterReducedSuspension
/-- Canonical basepoint of `IterReducedSuspension X x₀ n`. -/
def basepoint {X : Type u} (x₀ : X) (n : ℕ) : IterReducedSuspension X x₀ n :=
  (iterReducedSuspensionPair X x₀ n).2

instance instInhabited {X : Type u} (x₀ : X) (n : ℕ) :
    Inhabited (IterReducedSuspension X x₀ n) := ⟨basepoint x₀ n⟩

@[no_expose] instance instTopologicalSpace (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ n : ℕ, TopologicalSpace (IterReducedSuspension X x₀ n)
  | 0 => ‹TopologicalSpace X›
  | n + 1 =>
    let _ := instTopologicalSpace X x₀ n
    ReducedSuspension.instTopologicalSpace (IterReducedSuspension X x₀ n) (basepoint x₀ n)

instance instCompactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] (x₀ : X) :
    ∀ n : ℕ, CompactSpace (IterReducedSuspension X x₀ n)
  | 0 => ‹CompactSpace X›
  | n + 1 => let _ := instCompactSpace x₀ n; ReducedSuspension.instCompactSpace (basepoint x₀ n)

instance instT2Space {X : Type u} [TopologicalSpace X] [T2Space X] (x₀ : X) :
    ∀ n : ℕ, T2Space (IterReducedSuspension X x₀ n)
  | 0 => ‹T2Space X›
  | n + 1 => let _ := instT2Space x₀ n; ReducedSuspension.instT2Space (basepoint x₀ n)

/-- Canonical pointed homeomorphism `Σ⁰(X, x₀) ≃ₜ X`. -/
def zeroHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IterReducedSuspension X x₀ 0 ≃ₜ X := Homeomorph.refl X

@[simp, grind =] theorem zeroHomeomorph_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X) :
    zeroHomeomorph x₀ (basepoint x₀ 0) = x₀ := by rw [zeroHomeomorph]; rfl

/-- Canonical pointed homeomorphism `Σⁿ⁺¹(X, x₀) ≃ₜ Σ(Σⁿ(X, x₀))`. -/
def succHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    IterReducedSuspension X x₀ (n + 1) ≃ₜ
      ReducedSuspension (IterReducedSuspension X x₀ n) (basepoint x₀ n) := Homeomorph.refl _

@[simp, grind =] theorem succHomeomorph_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X)
    (n : ℕ) :
    succHomeomorph x₀ n (basepoint x₀ (n + 1)) = ReducedSuspension.basepoint (basepoint x₀ n) := by
  rw [succHomeomorph]; rfl

@[simp, grind =] theorem succHomeomorph_symm_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X)
    (n : ℕ) :
    (succHomeomorph x₀ n).symm (ReducedSuspension.basepoint (basepoint x₀ n)) =
      basepoint x₀ (n + 1) :=
  (succHomeomorph x₀ n).symm_apply_eq.mpr (succHomeomorph_basepoint x₀ n).symm

section Functorial
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}

private def mapBased (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, BasedMap (IterReducedSuspension X x₀ n) (IterReducedSuspension Y y₀ n)
      (basepoint x₀ n) (basepoint y₀ n)
  | 0 => ⟨f, hf⟩
  | n + 1 =>
    let p := mapBased f hf n
    ⟨(toCMap (succHomeomorph y₀ n).symm).comp
        ((ReducedSuspension.map p.val p.property).comp (toCMap (succHomeomorph x₀ n))),
      by simp [toCMap, ReducedSuspension.map_basepoint]⟩

/-- Functorial map `Σⁿ f : C(Σⁿ X, Σⁿ Y)` induced by `f : C(X, Y)` with `f x₀ = y₀`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    C(IterReducedSuspension X x₀ n, IterReducedSuspension Y y₀ n) := (mapBased f hf n).val

@[simp, grind =] theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    map f hf n (basepoint x₀ n) = basepoint y₀ n := (mapBased f hf n).property

private theorem map_succ (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    map f hf (n + 1) = (toCMap (succHomeomorph y₀ n).symm).comp
      ((ReducedSuspension.map (map f hf n) (map_basepoint f hf n)).comp
        (toCMap (succHomeomorph x₀ n))) := rfl

@[simp, grind =] theorem map_id (x₀ : X) :
    ∀ n : ℕ, map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) n = ContinuousMap.id _
  | 0 => rfl
  | n + 1 => by
    have ih := map_id x₀ n; rw [map_succ]; ext s
    simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rw [show ReducedSuspension.map _ _ = .id _ from
      ReducedSuspension.hom_ext fun ⟨_, _⟩ ↦ by rw [ReducedSuspension.map_mk, ih]; rfl]
    exact (succHomeomorph x₀ n).symm_apply_apply s

@[simp, grind =] theorem map_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, (map g hg n).comp (map f hf n) =
      map (g.comp f) ((ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)) n
  | 0 => rfl
  | n + 1 => by
    have ih := map_comp g hg f hf n; rw [map_succ, map_succ, map_succ]; ext s
    simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    congr 1; exact DFunLike.congr_fun ((ReducedSuspension.map_comp ..).trans
      (ReducedSuspension.hom_ext fun ⟨_, _⟩ ↦ by simp [ih])) _

/-- Pointed-homotopic maps `f₀ ≃_* f₁` induce pointed-homotopic maps `Σⁿ f₀ ≃_* Σⁿ f₁`. -/
theorem map_homotopicRel {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    ∀ n : ℕ, (map f₀ hf₀ n).HomotopicRel (map f₁ hf₁ n) {basepoint x₀ n}
  | 0 => h
  | n + 1 => by
    rw [map_succ, map_succ]
    refine (((ReducedSuspension.map_homotopicRel (map_basepoint f₀ hf₀ n) (map_basepoint f₁ hf₁ n)
      (map_homotopicRel hf₀ hf₁ h n)).precomp (toCMap (succHomeomorph x₀ n))).mono
      fun s hs ↦ ?_).comp_continuousMap (toCMap (succHomeomorph y₀ n).symm)
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff.mp hs]
    exact succHomeomorph_basepoint x₀ n

private theorem map_inv_comp (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ)
    (s : IterReducedSuspension X x₀ n) :
    map (toCMap e.symm) (e.symm_apply_eq.mpr he.symm) n (map (toCMap e) he n s) = s := by
  have hc : (toCMap e.symm).comp (toCMap e) = .id X := ContinuousMap.ext e.symm_apply_apply
  have hEq : map (x₀ := x₀) (y₀ := x₀) ((toCMap e.symm).comp (toCMap e))
      (by rw [hc]; rfl) n = .id _ := by simp [hc]
  exact DFunLike.congr_fun ((map_comp ..).trans hEq) s

/-- Congruence homeomorphism `Σⁿ X ≃ₜ Σⁿ Y` induced by `e : X ≃ₜ Y`. -/
def congrHomeomorph (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ) :
    IterReducedSuspension X x₀ n ≃ₜ IterReducedSuspension Y y₀ n :=
  homeoOfMaps (map (toCMap e) he n) (map (toCMap e.symm) (e.symm_apply_eq.mpr he.symm) n)
    (map_inv_comp e he n) (map_inv_comp e.symm (e.symm_apply_eq.mpr he.symm) n)

@[simp, grind =] theorem congrHomeomorph_basepoint (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ) :
    congrHomeomorph e he n (basepoint x₀ n) = basepoint y₀ n := map_basepoint (toCMap e) he n

private def addHomeomorphAux (x₀ : X) (m : ℕ) :
    ∀ n : ℕ, { e : IterReducedSuspension (IterReducedSuspension X x₀ m) (basepoint x₀ m) n ≃ₜ
        IterReducedSuspension X x₀ (m + n) //
      e (basepoint (basepoint x₀ m) n) = basepoint x₀ (m + n) }
  | 0 => ⟨Homeomorph.refl _, rfl⟩
  | n + 1 =>
    let p := addHomeomorphAux x₀ m n
    ⟨((succHomeomorph (basepoint x₀ m) n).trans
        (ReducedSuspension.congrHomeomorph p.val p.property)).trans
      (succHomeomorph x₀ (m + n)).symm, by simp; rfl⟩

/-- Canonical pointed additive homeomorphism `Σⁿ(Σᵐ(X, x₀)) ≃ₜ Σᵐ⁺ⁿ(X, x₀)`. -/
def addHomeomorph (x₀ : X) (m n : ℕ) :
    IterReducedSuspension (IterReducedSuspension X x₀ m) (basepoint x₀ m) n ≃ₜ
      IterReducedSuspension X x₀ (m + n) := (addHomeomorphAux x₀ m n).val

@[simp, grind =] theorem addHomeomorph_basepoint (x₀ : X) (m n : ℕ) :
    addHomeomorph x₀ m n (basepoint (basepoint x₀ m) n) = basepoint x₀ (m + n) :=
  (addHomeomorphAux x₀ m n).property
end Functorial
end IterReducedSuspension

/-! ### 6. Iterated smash powers -/

private def smashPowPair (X : Type u) (x₀ : X) : ℕ → Σ T : Type u, T
  | 0 => ⟨ULift.{u} Bool, ULift.up false⟩
  | n + 1 =>
    let p := smashPowPair X x₀ n
    ⟨SmashProduct p.1 p.2 X x₀, SmashProduct.basepoint p.2 x₀⟩

/-- The `n`-fold iterated smash power `X^{\wedge n}`, with `0 ↦ ULift S⁰` and
`n + 1 ↦ X^{\wedge n} ∧ X`. -/
def SmashPow (X : Type u) (x₀ : X) (n : ℕ) : Type u := (smashPowPair X x₀ n).1

namespace SmashPow
/-- Canonical basepoint of `SmashPow X x₀ n`. -/
def basepoint {X : Type u} (x₀ : X) (n : ℕ) : SmashPow X x₀ n := (smashPowPair X x₀ n).2

instance instInhabited {X : Type u} (x₀ : X) (n : ℕ) : Inhabited (SmashPow X x₀ n) :=
  ⟨basepoint x₀ n⟩

@[no_expose] instance instTopologicalSpace (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ n : ℕ, TopologicalSpace (SmashPow X x₀ n)
  | 0 => inferInstanceAs (TopologicalSpace (ULift.{u} Bool))
  | n + 1 =>
    let _ := instTopologicalSpace X x₀ n
    SmashProduct.instTopologicalSpace (SmashPow X x₀ n) (basepoint x₀ n) X x₀

instance instCompactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] (x₀ : X) :
    ∀ n : ℕ, CompactSpace (SmashPow X x₀ n)
  | 0 => (Homeomorph.ulift : ULift.{u} Bool ≃ₜ Bool).symm.compactSpace
  | n + 1 => let _ := instCompactSpace x₀ n; SmashProduct.instCompactSpace (basepoint x₀ n) x₀

instance instT2Space {X : Type u} [TopologicalSpace X] [T2Space X] (x₀ : X) :
    ∀ n : ℕ, T2Space (SmashPow X x₀ n)
  | 0 => (Homeomorph.ulift : ULift.{u} Bool ≃ₜ Bool).isEmbedding.t2Space
  | n + 1 => let _ := instT2Space x₀ n; SmashProduct.instT2Space (basepoint x₀ n) x₀

/-- Canonical pointed homeomorphism `X^{\wedge 0} ≃ₜ Bool` sending the basepoint to `false`. -/
def zeroHomeomorph (X : Type u) [TopologicalSpace X] (x₀ : X) : SmashPow X x₀ 0 ≃ₜ Bool :=
  Homeomorph.ulift

@[simp, grind =] theorem zeroHomeomorph_basepoint (X : Type u) [TopologicalSpace X] (x₀ : X) :
    zeroHomeomorph X x₀ (basepoint x₀ 0) = false := by rw [zeroHomeomorph]; rfl

/-- Canonical pointed homeomorphism `X^{\wedge 1} ≃ₜ X`. -/
def oneHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) : SmashPow X x₀ 1 ≃ₜ X :=
  SmashProduct.uliftBoolLeftHomeomorph x₀

@[simp, grind =] theorem oneHomeomorph_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X) :
    oneHomeomorph x₀ (basepoint x₀ 1) = x₀ := SmashProduct.uliftBoolLeftHomeomorph_basepoint x₀

/-- Canonical pointed homeomorphism `X^{\wedge (n + 1)} ≃ₜ X^{\wedge n} ∧ X`. -/
def succHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    SmashPow X x₀ (n + 1) ≃ₜ SmashProduct (SmashPow X x₀ n) (basepoint x₀ n) X x₀ :=
  Homeomorph.refl _

@[simp, grind =] theorem succHomeomorph_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X)
    (n : ℕ) :
    succHomeomorph x₀ n (basepoint x₀ (n + 1)) = SmashProduct.basepoint (basepoint x₀ n) x₀ := by
  rw [succHomeomorph]; rfl

@[simp, grind =] theorem succHomeomorph_symm_basepoint {X : Type u} [TopologicalSpace X] (x₀ : X)
    (n : ℕ) :
    (succHomeomorph x₀ n).symm (SmashProduct.basepoint (basepoint x₀ n) x₀) =
      basepoint x₀ (n + 1) :=
  (succHomeomorph x₀ n).symm_apply_eq.mpr (succHomeomorph_basepoint x₀ n).symm

section Functorial
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}

private def mapBased (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, BasedMap (SmashPow X x₀ n) (SmashPow Y y₀ n) (basepoint x₀ n) (basepoint y₀ n)
  | 0 => ⟨⟨fun b : ULift.{u} Bool ↦ ULift.up.{v} b.down,
      (Homeomorph.ulift : ULift.{v} Bool ≃ₜ Bool).symm.continuous.comp
        (Homeomorph.ulift : ULift.{u} Bool ≃ₜ Bool).continuous⟩, rfl⟩
  | n + 1 =>
    let p := mapBased f hf n
    ⟨(toCMap (succHomeomorph y₀ n).symm).comp
        ((SmashProduct.map p.val p.property f hf).comp (toCMap (succHomeomorph x₀ n))),
      by simp [toCMap, SmashProduct.map_basepoint]⟩

/-- Functorial map `f^{\wedge n} : C(X^{\wedge n}, Y^{\wedge n})`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) : C(SmashPow X x₀ n, SmashPow Y y₀ n) :=
  (mapBased f hf n).val

@[simp, grind =] theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    map f hf n (basepoint x₀ n) = basepoint y₀ n := (mapBased f hf n).property

private theorem map_succ (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    map f hf (n + 1) = (toCMap (succHomeomorph y₀ n).symm).comp
      ((SmashProduct.map (map f hf n) (map_basepoint f hf n) f hf).comp
        (toCMap (succHomeomorph x₀ n))) := rfl

@[simp, grind =] theorem map_id (x₀ : X) :
    ∀ n : ℕ, map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) n = ContinuousMap.id _
  | 0 => ContinuousMap.ext fun _ ↦ rfl
  | n + 1 => by
    have ih := map_id x₀ n; rw [map_succ]; ext s
    simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rw [show SmashProduct.map _ _ _ _ = .id _ from
      SmashProduct.hom_ext fun ⟨_, _⟩ ↦ by rw [SmashProduct.map_mk, ih]; rfl]
    exact (succHomeomorph x₀ n).symm_apply_apply s

@[simp, grind =] theorem map_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, (map g hg n).comp (map f hf n) =
      map (g.comp f) ((ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)) n
  | 0 => ContinuousMap.ext fun _ ↦ rfl
  | n + 1 => by
    have ih := map_comp g hg f hf n; rw [map_succ, map_succ, map_succ]; ext s
    simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    congr 1; exact DFunLike.congr_fun
      ((SmashProduct.map_comp (map g hg n) (map_basepoint g hg n) g hg
          (map f hf n) (map_basepoint f hf n) f hf).trans
        (SmashProduct.hom_ext fun ⟨_, _⟩ ↦ by simp [ih])) _

/-- Pointed-homotopic maps `f₀ ≃_* f₁` induce pointed-homotopic smash powers. -/
theorem map_homotopicRel {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    ∀ n : ℕ, (map f₀ hf₀ n).HomotopicRel (map f₁ hf₁ n) {basepoint x₀ n}
  | 0 => .refl _
  | n + 1 => by
    rw [map_succ, map_succ]
    refine (((SmashProduct.map_homotopicRel (map_basepoint f₀ hf₀ n) (map_basepoint f₁ hf₁ n)
      (map_homotopicRel hf₀ hf₁ h n) hf₀ hf₁ h).precomp (toCMap (succHomeomorph x₀ n))).mono
      fun s hs ↦ ?_).comp_continuousMap (toCMap (succHomeomorph y₀ n).symm)
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff.mp hs]
    exact succHomeomorph_basepoint x₀ n

private theorem map_inv_comp (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ) (s : SmashPow X x₀ n) :
    map (toCMap e.symm) (e.symm_apply_eq.mpr he.symm) n (map (toCMap e) he n s) = s := by
  have hc : (toCMap e.symm).comp (toCMap e) = .id X := ContinuousMap.ext e.symm_apply_apply
  have hEq : map (x₀ := x₀) (y₀ := x₀) ((toCMap e.symm).comp (toCMap e))
      (by rw [hc]; rfl) n = .id _ := by simp [hc]
  exact DFunLike.congr_fun ((map_comp ..).trans hEq) s

/-- Congruence homeomorphism `X^{\wedge n} ≃ₜ Y^{\wedge n}` induced by `e : X ≃ₜ Y`. -/
def congrHomeomorph (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ) :
    SmashPow X x₀ n ≃ₜ SmashPow Y y₀ n :=
  homeoOfMaps (map (toCMap e) he n) (map (toCMap e.symm) (e.symm_apply_eq.mpr he.symm) n)
    (map_inv_comp e he n) (map_inv_comp e.symm (e.symm_apply_eq.mpr he.symm) n)

@[simp, grind =] theorem congrHomeomorph_basepoint (e : X ≃ₜ Y) (he : e x₀ = y₀) (n : ℕ) :
    congrHomeomorph e he n (basepoint x₀ n) = basepoint y₀ n := map_basepoint (toCMap e) he n

private def addHomeomorphAux [CompactSpace X] [T2Space X] (x₀ : X) (m : ℕ) :
    ∀ n : ℕ, { e : SmashProduct (SmashPow X x₀ m) (basepoint x₀ m) (SmashPow X x₀ n)
          (basepoint x₀ n) ≃ₜ SmashPow X x₀ (m + n) //
        e (SmashProduct.basepoint (basepoint x₀ m) (basepoint x₀ n)) = basepoint x₀ (m + n) }
  | 0 => ⟨SmashProduct.uliftBoolRightHomeomorph (basepoint x₀ m),
      SmashProduct.uliftBoolRightHomeomorph_basepoint (basepoint x₀ m)⟩
  | n + 1 =>
    let p := addHomeomorphAux x₀ m n
    ⟨(((SmashProduct.congrHomeomorph (Homeomorph.refl (SmashPow X x₀ m))
          (homeo_refl_apply (basepoint x₀ m)) (succHomeomorph x₀ n)
          (succHomeomorph_basepoint x₀ n)).trans
        (SmashProduct.assocHomeomorph (basepoint x₀ m) (basepoint x₀ n) x₀).symm).trans
        (SmashProduct.congrHomeomorph p.val p.property (Homeomorph.refl X)
            (homeo_refl_apply x₀))).trans
        (succHomeomorph x₀ (m + n)).symm, by simp; rfl⟩

/-- Canonical pointed additive homeomorphism `X^{\wedge m} ∧ X^{\wedge n} ≃ₜ X^{\wedge (m + n)}`
for a compact Hausdorff pointed space `(X, x₀)`. -/
def addHomeomorph [CompactSpace X] [T2Space X] (x₀ : X) (m n : ℕ) :
    SmashProduct (SmashPow X x₀ m) (basepoint x₀ m) (SmashPow X x₀ n) (basepoint x₀ n) ≃ₜ
      SmashPow X x₀ (m + n) := (addHomeomorphAux x₀ m n).val

@[simp, grind =] theorem addHomeomorph_basepoint [CompactSpace X] [T2Space X] (x₀ : X) (m n : ℕ) :
    addHomeomorph x₀ m n (SmashProduct.basepoint (basepoint x₀ m) (basepoint x₀ n)) =
      basepoint x₀ (m + n) := (addHomeomorphAux x₀ m n).property
end Functorial
end SmashPow
end TauCeti
