module

public import PaperLib.CategoryTheory.Garside.Divisibility

/-!
# Weak RC-, Co-RC-, LC-, and RLC-Systems, Unital Completions, and Path Grid Extensions

Foundational theory of partial right-cyclic, co-right-cyclic, left-cyclic, and combined
RLC-systems on quivers, unit families, unital completions, and inductive path-grid extensions
(Dehornoy et al., Chapter XIV).

## Main declarations

* `IsWeakRC`, `IsLeftInjectiveWeakRC`, `IsLeftNondegenerateWeakRC`
* `IsWeakCoRC`, `IsLeftInjectiveWeakCoRC`, `IsLeftNondegenerateWeakCoRC`, `bulletOp`, `starOp`,
  `isWeakCoRC_iff_isWeakRC_op`, `isWeakRC_iff_isWeakCoRC_op`, `lstarToBullet`, `IsWeakLC`,
  `IsWeakRLC`
* `IsUnitFamily`, `IsUnitFamily.unique`, `IsUnitEdge`, `IsUnitalWeakRC`
* `UnitCompletion`, `UnitCompletion.unit`, `UnitCompletion.isUnit`, `UnitCompletion.star`,
  `UnitCompletion.isUnitalWeakRC`, `UnitCompletion.bullet`, `UnitCompletion.instIsWeakCoRC`
* `pathStep`, `pathGrid`, `pathStar`, `pathsStar`, `pathsStar_isWeakRC`, `QuiverPathAll`,
  `IsUnitPath`, `pathStar_unitPath_left`, `pathStar_unitPath_right`
* `codiscreteBoolXorStar`, `codiscreteBoolXorLStar`, `witness_codiscreteBoolXorStar`,
  `witness_codiscreteBoolXorRLC`, `zmod3NonInjStar`, `witness_zmod3NonInjStar_completion_fails`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace CategoryTheory.Garside

open CategoryTheory Opposite

universe u v u' v'

/-! ### Section 1: Weak RC-, Co-RC-, LC-, and RLC-Systems -/

section CyclicSystems

variable {V : Type u} [Quiver.{v} V]

/-- A partial operation `star` on co-initial arrows of `V` is a weak RC-system if definedness
is symmetric, `star x y` and `star y x` share the same target, and the right-cyclic cube law
`(x ⋆ y) ⋆ (x ⋆ z) = (y ⋆ x) ⋆ (y ⋆ z)` holds wherever the left side is defined. -/
class IsWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop where
  /-- Definedness of `star x y` is symmetric in `x` and `y`. -/
  symm : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (star x y).isSome ↔ (star y x).isSome
  /-- When `star x y` and `star y x` are defined, their targets coincide. -/
  target_eq : ∀ ⦃a b c : V⦄ {x : a ⟶ b} {y : a ⟶ c} {xy : Quiver.Star b} {yx : Quiver.Star c},
    star x y = some xy → star y x = some yx → xy.1 = yx.1
  /-- Whenever `x ⋆ y`, `x ⋆ z`, and `(x ⋆ y) ⋆ (x ⋆ z)` are defined, `y ⋆ z` and
  `(y ⋆ x) ⋆ (y ⋆ z)` are defined and agree in `Quiver.Total V`. -/
  rc_law : ∀ ⦃a b c d : V⦄ {x : a ⟶ b} {y : a ⟶ c} {z : a ⟶ d}
      {xy xz : Quiver.Star b} {lhs : Quiver.Star xy.1},
    star x y = some xy → star x z = some xz → star xy.2 xz.2 = some lhs →
    ∃ (yz yx : Quiver.Star c) (rhs : Quiver.Star yx.1),
      star y z = some yz ∧ star y x = some yx ∧ star yx.2 yz.2 = some rhs ∧
      (Quiver.Total.mk xy.1 lhs.1 lhs.2 : Quiver.Total V) = Quiver.Total.mk yx.1 rhs.1 rhs.2

/-- Symmetry of definedness paired with target matching for a weak RC-system. -/
theorem IsWeakRC.exists_symm {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsWeakRC star] {a b c : V} {x : a ⟶ b} {y : a ⟶ c} {xy : Quiver.Star b}
    (hxy : star x y = some xy) : ∃ yx : Quiver.Star c, star y x = some yx ∧ xy.1 = yx.1 := by
  obtain ⟨yx, hyx⟩ :=
    Option.isSome_iff_exists.mp ((IsWeakRC.symm (star := star) x y).mp (by rw [hxy]; rfl))
  exact ⟨yx, hyx, IsWeakRC.target_eq hxy hyx⟩

/-- Equational form of the RC-law when all six partial operations are already witnessed. -/
theorem IsWeakRC.rc_law_eq {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsWeakRC star] {a b c d : V} {x : a ⟶ b} {y : a ⟶ c} {z : a ⟶ d} {xy xz : Quiver.Star b}
    {lhs : Quiver.Star xy.1} {yz yx : Quiver.Star c} {rhs : Quiver.Star yx.1}
    (hxy : star x y = some xy) (hxz : star x z = some xz) (hlhs : star xy.2 xz.2 = some lhs)
    (hyz : star y z = some yz) (hyx : star y x = some yx) (hrhs : star yx.2 yz.2 = some rhs) :
    (Quiver.Total.mk xy.1 lhs.1 lhs.2 : Quiver.Total V) = Quiver.Total.mk yx.1 rhs.1 rhs.2 := by
  obtain ⟨_, _, _, hyz', hyx', hrhs', heq⟩ := IsWeakRC.rc_law hxy hxz hlhs
  cases hyz'.symm.trans hyz; cases hyx'.symm.trans hyx; cases hrhs'.symm.trans hrhs; exact heq

/-- A partial operation `star` is left-injective if `star x y₁ = some z` and `star x y₂ = some z`
force `y₁ = y₂` in `Quiver.Star a`. -/
class IsLeftInjectiveWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop where
  /-- Injectivity of `star x` on co-initial arrows where defined. -/
  left_inj : ∀ ⦃a b c₁ c₂ : V⦄ (x : a ⟶ b) {y₁ : a ⟶ c₁} {y₂ : a ⟶ c₂} {z : Quiver.Star b},
    star x y₁ = some z → star x y₂ = some z → Quiver.Star.mk y₁ = Quiver.Star.mk y₂

/-- Left-injectivity for arrows sharing both source and target. -/
theorem IsLeftInjectiveWeakRC.eq_of_star_eq
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsLeftInjectiveWeakRC star] {a b c : V} (x : a ⟶ b) {y₁ y₂ : a ⟶ c} {z : Quiver.Star b}
    (h₁ : star x y₁ = some z) (h₂ : star x y₂ = some z) : y₁ = y₂ :=
  eq_of_heq (Sigma.mk.inj (IsLeftInjectiveWeakRC.left_inj x h₁ h₂)).2

/-- A partial operation `star` is left-non-degenerate if every arrow `x : a ⟶ b` acts on
`Quiver.Star a` everywhere as a bijection `Quiver.Star a → Quiver.Star b`. -/
class IsLeftNondegenerateWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop where
  /-- Left action by `x : a ⟶ b` induces a bijection `Quiver.Star a → Quiver.Star b`. -/
  bijective_leftAct : ∀ ⦃a b : V⦄ (x : a ⟶ b), ∃ f : Quiver.Star a → Quiver.Star b,
    Function.Bijective f ∧ ∀ y : Quiver.Star a, star x y.2 = some (f y)

/-- The bijection `Quiver.Star a ≃ Quiver.Star b` induced by left action of `x : a ⟶ b`. -/
noncomputable def IsLeftNondegenerateWeakRC.leftActEquiv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsLeftNondegenerateWeakRC star] {a b : V} (x : a ⟶ b) : Quiver.Star a ≃ Quiver.Star b :=
  let h := bijective_leftAct (star := star) x; Equiv.ofBijective h.choose h.choose_spec.1

theorem IsLeftNondegenerateWeakRC.star_eq_leftActEquiv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsLeftNondegenerateWeakRC star] {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    star x y = some (leftActEquiv star x (Quiver.Star.mk y)) :=
  (Classical.choose_spec (bijective_leftAct (star := star) x)).2 (Quiver.Star.mk y)

/-- Every left-non-degenerate weak RC-system is left-injective. -/
instance IsLeftNondegenerateWeakRC.toIsLeftInjectiveWeakRC
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsLeftNondegenerateWeakRC star] : IsLeftInjectiveWeakRC star where
  left_inj _ _ _ _ x y₁ y₂ _ h₁ h₂ := by
    rw [star_eq_leftActEquiv star x y₁] at h₁; rw [star_eq_leftActEquiv star x y₂] at h₂
    exact (leftActEquiv star x).injective (Option.some.inj (h₁.trans h₂.symm))

/-- Dual to `IsWeakRC`: a partial operation `bullet` on co-terminal arrows of `V` is a weak
co-RC-system if definedness is symmetric, `bullet x y` and `bullet y x` share the same source,
and the co-RC cube law `(x • y) • (x • z) = (y • x) • (y • z)` holds. -/
class IsWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) : Prop where
  /-- Definedness of `bullet x y` is symmetric in `x` and `y`. -/
  symm : ∀ ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c), (bullet x y).isSome ↔ (bullet y x).isSome
  /-- When `bullet x y` and `bullet y x` are defined, their sources coincide. -/
  source_eq : ∀ ⦃a b c : V⦄ {x : a ⟶ c} {y : b ⟶ c} {xy : Quiver.Costar a} {yx : Quiver.Costar b},
    bullet x y = some xy → bullet y x = some yx → xy.1 = yx.1
  /-- Whenever `x • y`, `x • z`, and `(x • y) • (x • z)` are defined, `y • z` and
  `(y • x) • (y • z)` are defined and agree in `Quiver.Total V`. -/
  co_rc_law : ∀ ⦃a b c d : V⦄ {x : a ⟶ d} {y : b ⟶ d} {z : c ⟶ d}
      {xy xz : Quiver.Costar a} {lhs : Quiver.Costar xy.1},
    bullet x y = some xy → bullet x z = some xz → bullet xy.2 xz.2 = some lhs →
    ∃ (yz yx : Quiver.Costar b) (rhs : Quiver.Costar yx.1),
      bullet y z = some yz ∧ bullet y x = some yx ∧ bullet yx.2 yz.2 = some rhs ∧
      (Quiver.Total.mk lhs.1 xy.1 lhs.2 : Quiver.Total V) = Quiver.Total.mk rhs.1 yx.1 rhs.2

/-- A partial co-terminal operation `bullet` is left-injective if `bullet x y₁ = some z` and
`bullet x y₂ = some z` force `y₁ = y₂` in `Quiver.Costar c`. -/
class IsLeftInjectiveWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) : Prop where
  /-- Injectivity of `bullet x` on co-terminal arrows where defined. -/
  left_inj : ∀ ⦃a₁ a₂ b c : V⦄ (x : b ⟶ c) {y₁ : a₁ ⟶ c} {y₂ : a₂ ⟶ c} {z : Quiver.Costar b},
    bullet x y₁ = some z → bullet x y₂ = some z → Quiver.Costar.mk y₁ = Quiver.Costar.mk y₂

/-- Left-injectivity for co-terminal arrows sharing both source and target. -/
theorem IsLeftInjectiveWeakCoRC.eq_of_bullet_eq
    {bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)}
    [IsLeftInjectiveWeakCoRC bullet] {a b c : V} (x : b ⟶ c) {y₁ y₂ : a ⟶ c}
    {z : Quiver.Costar b} (h₁ : bullet x y₁ = some z) (h₂ : bullet x y₂ = some z) : y₁ = y₂ :=
  eq_of_heq (Sigma.mk.inj (IsLeftInjectiveWeakCoRC.left_inj x h₁ h₂)).2

/-- A partial co-terminal operation `bullet` is left-non-degenerate if every arrow `x : a ⟶ c`
acts on `Quiver.Costar c` everywhere as a bijection `Quiver.Costar c → Quiver.Costar a`. -/
class IsLeftNondegenerateWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) : Prop where
  /-- Left action by `x : a ⟶ c` induces a bijection `Quiver.Costar c → Quiver.Costar a`. -/
  bijective_leftAct : ∀ ⦃a c : V⦄ (x : a ⟶ c), ∃ f : Quiver.Costar c → Quiver.Costar a,
    Function.Bijective f ∧ ∀ y : Quiver.Costar c, bullet x y.2 = some (f y)

/-- The bijection `Quiver.Costar c ≃ Quiver.Costar a` induced by left action of `x : a ⟶ c`. -/
noncomputable def IsLeftNondegenerateWeakCoRC.leftActEquiv
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a))
    [IsLeftNondegenerateWeakCoRC bullet] {a c : V} (x : a ⟶ c) :
    Quiver.Costar c ≃ Quiver.Costar a :=
  let h := bijective_leftAct (bullet := bullet) x; Equiv.ofBijective h.choose h.choose_spec.1

theorem IsLeftNondegenerateWeakCoRC.bullet_eq_leftActEquiv
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a))
    [IsLeftNondegenerateWeakCoRC bullet] {a b c : V} (x : a ⟶ c) (y : b ⟶ c) :
    bullet x y = some (leftActEquiv bullet x (Quiver.Costar.mk y)) :=
  (Classical.choose_spec (bijective_leftAct (bullet := bullet) x)).2 (Quiver.Costar.mk y)

/-- Every left-non-degenerate weak co-RC-system is left-injective. -/
instance IsLeftNondegenerateWeakCoRC.toIsLeftInjectiveWeakCoRC
    {bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)}
    [IsLeftNondegenerateWeakCoRC bullet] : IsLeftInjectiveWeakCoRC bullet where
  left_inj _ _ _ _ x y₁ y₂ _ h₁ h₂ := by
    rw [bullet_eq_leftActEquiv bullet x y₁] at h₁; rw [bullet_eq_leftActEquiv bullet x y₂] at h₂
    exact (leftActEquiv bullet x).injective (Option.some.inj (h₁.trans h₂.symm))

/-- Dualize a co-terminal operation `bullet` on `V` into a co-initial operation on `Vᵒᵖ`. -/
def bulletOp (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    ∀ ⦃a b c : Vᵒᵖ⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b) :=
  fun ⦃_ _ _⦄ x y ↦ (bullet x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩

theorem bulletOp_def (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    bulletOp bullet = fun ⦃_ _ _⦄ x y ↦
      (bullet x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩ := rfl

@[simp, grind =] theorem bulletOp_apply
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a))
    {a b c : Vᵒᵖ} (x : a ⟶ b) (y : a ⟶ c) : bulletOp bullet x y =
      (bullet x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩ := rfl

/-- Dualize a co-initial operation `star` on `V` into a co-terminal operation on `Vᵒᵖ`. -/
def starOp (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) :
    ∀ ⦃a b c : Vᵒᵖ⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a) :=
  fun ⦃_ _ _⦄ x y ↦ (star x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩

theorem starOp_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) :
    starOp star = fun ⦃_ _ _⦄ x y ↦
      (star x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩ := rfl

@[simp, grind =] theorem starOp_apply
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {a b c : Vᵒᵖ} (x : a ⟶ c) (y : b ⟶ c) : starOp star x y =
      (star x.unop y.unop).map fun r ↦ ⟨Opposite.op r.1, Quiver.Hom.op r.2⟩ := rfl

private lemma total_op_eq_iff {a b c d : V} {f : a ⟶ b} {g : c ⟶ d} :
    (Quiver.Total.mk (Opposite.op b) (Opposite.op a) f.op : Quiver.Total Vᵒᵖ) =
        Quiver.Total.mk (Opposite.op d) (Opposite.op c) g.op ↔
      (Quiver.Total.mk a b f : Quiver.Total V) = Quiver.Total.mk c d g := by
  constructor <;> intro h <;> obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp h
  · obtain rfl := Opposite.op_injective h1; obtain rfl := Opposite.op_injective h2
    rw [Quiver.Hom.op_inj (eq_of_heq h3)]
  · dsimp at h1 h2 h3; subst h1 h2; rw [eq_of_heq h3]

private lemma isWeakRC_of_quiverEquiv {W : Type u'} [Quiver.{v'} W]
    {starV : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {starW : ∀ ⦃a b c : W⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    (φ : V → W) (hφ : Function.Injective φ) (ψ : ∀ ⦃a b : V⦄, (a ⟶ b) → (φ a ⟶ φ b))
    (ψInv : ∀ ⦃a b : V⦄, (φ a ⟶ φ b) → (a ⟶ b)) (hψl : ∀ ⦃a b : V⦄ (f : a ⟶ b), ψInv (ψ f) = f)
    (hstar : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      (starV x y).map (fun r ↦ ⟨φ r.1, ψ r.2⟩) = starW (ψ x) (ψ y))
    (hW : IsWeakRC starW) : IsWeakRC starV := by
  refine ⟨fun _ _ _ x y ↦ ?_, fun _ _ _ x y _ _ hxy hyx ↦ ?_,
    fun _ _ _ _ x y z xy xz lhs hxy hxz hlhs ↦ ?_⟩
  · have hx := congrArg Option.isSome (hstar x y); have hy := congrArg Option.isSome (hstar y x)
    simp only [Option.isSome_map] at hx hy; rw [hx, hy]; exact hW.symm (ψ x) (ψ y)
  · have hx : starW (ψ x) (ψ y) = _ := (hstar x y).symm.trans (by rw [hxy])
    have hy : starW (ψ y) (ψ x) = _ := (hstar y x).symm.trans (by rw [hyx])
    exact hφ (hW.target_eq hx hy)
  · have hx : starW (ψ x) (ψ y) = _ := (hstar x y).symm.trans (by rw [hxy])
    have hy : starW (ψ x) (ψ z) = _ := (hstar x z).symm.trans (by rw [hxz])
    have hl : starW (ψ xy.2) (ψ xz.2) = _ := (hstar xy.2 xz.2).symm.trans (by rw [hlhs])
    obtain ⟨yz', yx', rhs', hyz', hyx', hrhs', heq⟩ := hW.rc_law hx hy hl
    obtain ⟨yz₀, hyz₀, rfl⟩ := Option.map_eq_some_iff.mp (by rw [hstar y z, hyz'])
    obtain ⟨yx₀, hyx₀, rfl⟩ := Option.map_eq_some_iff.mp (by rw [hstar y x, hyx'])
    obtain ⟨rhs₀, hrhs₀, rfl⟩ := Option.map_eq_some_iff.mp (by rw [hstar yx₀.2 yz₀.2, hrhs'])
    refine ⟨yz₀, yx₀, rhs₀, hyz₀, hyx₀, hrhs₀, ?_⟩
    obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp heq; dsimp at h1 h2 h3
    rcases xy with ⟨u₁, f₁⟩; rcases yx₀ with ⟨u₂, f₂⟩
    rcases lhs with ⟨v₁, g₁⟩; rcases rhs₀ with ⟨v₂, g₂⟩
    obtain rfl : u₁ = u₂ := hφ h1; obtain rfl : v₁ = v₂ := hφ h2
    have h' := congrArg (fun f : φ u₁ ⟶ φ v₁ ↦ ψInv f) (eq_of_heq h3)
    simp only [hψl] at h'; rw [h']

/-- `bullet` is a weak co-RC-system on `V` iff `bulletOp bullet` is a weak RC-system on `Vᵒᵖ`. -/
theorem isWeakCoRC_iff_isWeakRC_op
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsWeakCoRC bullet ↔ IsWeakRC (bulletOp bullet) := by
  have op_eq : ∀ {u v w : V} {p : u ⟶ w} {q : v ⟶ w} {r : Quiver.Costar u},
      bullet p q = some r → bulletOp bullet p.op q.op = some ⟨op r.1, r.2.op⟩ :=
    fun hp ↦ by rw [bulletOp_apply, Quiver.Hom.unop_op, Quiver.Hom.unop_op, hp]; rfl
  constructor <;> intro h
  · refine ⟨fun _ _ _ x y ↦ by simp [bulletOp, h.symm x.unop y.unop],
      fun _ _ _ _ _ _ _ hxy hyx ↦ ?_, fun _ _ _ _ _ _ _ _ _ _ hxy hxz hlhs ↦ ?_⟩
    · simp only [bulletOp_apply, Option.map_eq_some_iff] at hxy hyx
      obtain ⟨_, hxy₀, rfl⟩ := hxy; obtain ⟨_, hyx₀, rfl⟩ := hyx
      exact congrArg Opposite.op (h.source_eq hxy₀ hyx₀)
    · simp only [bulletOp_apply, Option.map_eq_some_iff] at hxy hxz hlhs
      obtain ⟨xy₀, hxy₀, rfl⟩ := hxy; obtain ⟨xz₀, hxz₀, rfl⟩ := hxz
      obtain ⟨lhs₀, hlhs₀, rfl⟩ := hlhs
      obtain ⟨yz₀, yx₀, rhs₀, hyz₀, hyx₀, hrhs₀, heq⟩ := h.co_rc_law hxy₀ hxz₀ hlhs₀
      exact ⟨⟨op yz₀.1, yz₀.2.op⟩, ⟨op yx₀.1, yx₀.2.op⟩, ⟨op rhs₀.1, rhs₀.2.op⟩,
        op_eq hyz₀, op_eq hyx₀, op_eq hrhs₀, total_op_eq_iff.mpr heq⟩
  · refine ⟨fun _ _ _ x y ↦ by simpa [bulletOp] using h.symm x.op y.op,
      fun _ _ _ x y xy yx hxy hyx ↦ Opposite.op_injective (h.target_eq (op_eq hxy) (op_eq hyx)),
      fun _ _ _ _ x y z xy xz lhs hxy hxz hlhs ↦ ?_⟩
    obtain ⟨yz', yx', rhs', hyz', hyx', hrhs', heq⟩ :=
      h.rc_law (op_eq hxy) (op_eq hxz) (op_eq hlhs)
    simp only [bulletOp_apply, Quiver.Hom.unop_op, Option.map_eq_some_iff] at hyz' hyx' hrhs'
    obtain ⟨yz₀, hyz₀, rfl⟩ := hyz'; obtain ⟨yx₀, hyx₀, rfl⟩ := hyx'
    obtain ⟨rhs₀, hrhs₀, rfl⟩ := hrhs'
    exact ⟨yz₀, yx₀, rhs₀, hyz₀, hyx₀, hrhs₀, total_op_eq_iff.mp heq⟩

/-- `star` is a weak RC-system on `V` iff `starOp star` is a weak co-RC-system on `Vᵒᵖ`. -/
theorem isWeakRC_iff_isWeakCoRC_op
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) :
    IsWeakRC star ↔ IsWeakCoRC (starOp star) := by
  rw [isWeakCoRC_iff_isWeakRC_op]; constructor <;> intro h
  · refine isWeakRC_of_quiverEquiv (V := (Vᵒᵖ)ᵒᵖ) (W := V) (fun a ↦ a.unop.unop)
      (fun _ _ h' ↦ congrArg (fun v ↦ op (op v)) h') (fun _ _ f ↦ f.unop.unop)
      (fun _ _ f ↦ f.op.op) (fun _ _ _ ↦ rfl) (fun _ _ _ x y ↦ by
        cases hx : star x.unop.unop y.unop.unop <;> simp [bulletOp, starOp, hx]) h
  · refine isWeakRC_of_quiverEquiv (V := V) (W := (Vᵒᵖ)ᵒᵖ) (fun a ↦ op (op a))
      (fun _ _ h' ↦ op_injective (op_injective h')) (fun _ _ f ↦ f.op.op)
      (fun _ _ f ↦ f.unop.unop) (fun _ _ _ ↦ rfl)
      (fun _ _ _ x y ↦ by cases hx : star x y <;> simp [bulletOp, starOp, hx]) h

/-- Left-injectivity of a co-RC operation matches left-injectivity of its opposite on `Vᵒᵖ`. -/
theorem isLeftInjectiveWeakCoRC_iff_op
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsLeftInjectiveWeakCoRC bullet ↔ IsLeftInjectiveWeakRC (bulletOp bullet) := by
  constructor <;> intro h
  · refine ⟨fun _ _ ⟨c₁⟩ ⟨c₂⟩ x _ _ _ h₁ h₂ ↦ ?_⟩
    simp only [bulletOp_apply, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨⟨_, _⟩, hz₁, rfl⟩ := h₁; obtain ⟨⟨_, _⟩, hz₂, hz⟩ := h₂
    obtain ⟨hw, hg⟩ := Sigma.mk.inj hz; obtain rfl := Opposite.op_injective hw
    obtain rfl := Quiver.Hom.op_inj (eq_of_heq hg)
    obtain ⟨hc, hy'⟩ := Sigma.mk.inj (h.left_inj x.unop hz₁ hz₂)
    subst hc; rw [Quiver.Hom.unop_inj (eq_of_heq hy')]
  · refine ⟨fun _ _ _ _ x y₁ y₂ z h₁ h₂ ↦ ?_⟩
    have op_eq : ∀ {u : V} (w : u ⟶ _),
        bullet x w = some z → bulletOp bullet x.op w.op = some ⟨op z.1, z.2.op⟩ :=
      fun _ hw ↦ by rw [bulletOp_apply, Quiver.Hom.unop_op, Quiver.Hom.unop_op, hw]; rfl
    obtain ⟨ha, hy'⟩ := Sigma.mk.inj (h.left_inj x.op (op_eq y₁ h₁) (op_eq y₂ h₂))
    obtain rfl := Opposite.op_injective ha; rw [Quiver.Hom.op_inj (eq_of_heq hy')]

/-- Left-non-degeneracy of a co-RC operation matches left-non-degeneracy of its opposite on
`Vᵒᵖ`. -/
theorem isLeftNondegenerateWeakCoRC_iff_op
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsLeftNondegenerateWeakCoRC bullet ↔ IsLeftNondegenerateWeakRC (bulletOp bullet) := by
  let eCostar (u : V) : Quiver.Costar u ≃ Quiver.Star (Opposite.op u) :=
    ⟨fun p ↦ ⟨op p.1, p.2.op⟩, fun p ↦ ⟨p.1.unop, p.2.unop⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_⟩, _⟩ ↦ rfl⟩
  constructor <;> intro h
  · refine ⟨fun ⟨a⟩ ⟨b⟩ x ↦ ?_⟩; obtain ⟨f, hf, hspec⟩ := h.bijective_leftAct x.unop
    exact ⟨fun y ↦ eCostar b (f ((eCostar a).symm y)),
      (eCostar b).bijective.comp (hf.comp (eCostar a).symm.bijective), fun y ↦ by
        have hs := hspec ((eCostar a).symm y); dsimp [eCostar] at hs
        rw [bulletOp_apply, hs]; rfl⟩
  · refine ⟨fun a c x ↦ ?_⟩; obtain ⟨f, hf, hspec⟩ := h.bijective_leftAct x.op
    refine ⟨fun y ↦ (eCostar a).symm (f (eCostar c y)),
      (eCostar a).symm.bijective.comp (hf.comp (eCostar c).bijective), fun y ↦ ?_⟩
    have hs := hspec ⟨op y.1, y.2.op⟩
    simp only [bulletOp_apply, Quiver.Hom.unop_op, Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, heq⟩ := hs; rw [hr]
    exact congrArg some ((Equiv.eq_symm_apply (eCostar a)).mpr heq)

/-- Convert a weak LC operation `lstar` (`x lstar y` with target `source y`) to the co-RC
operation `x • y := y lstar x` (with target `source x`). -/
def lstarToBullet (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) :
    ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a) := fun _ _ _ x y ↦ lstar y x

theorem lstarToBullet_def (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) :
    lstarToBullet lstar = fun _ _ _ x y ↦ lstar y x := rfl

@[simp, grind =] theorem lstarToBullet_apply
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b))
    {a b c : V} (x : a ⟶ c) (y : b ⟶ c) : lstarToBullet lstar x y = lstar y x := rfl

/-- A partial co-terminal operation `lstar` is a weak LC-system if `x • y := y lstar x` is a weak
co-RC-system. -/
class IsWeakLC {V : Type u} [Quiver.{v} V]
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) : Prop where
  /-- The reversed operation `lstarToBullet lstar` satisfies `IsWeakCoRC`. -/
  toIsWeakCoRC : IsWeakCoRC (lstarToBullet lstar)

theorem isWeakLC_def (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) :
    IsWeakLC lstar ↔ IsWeakCoRC (lstarToBullet lstar) := ⟨fun h ↦ h.toIsWeakCoRC, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isWeakLC_iff
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) :
    IsWeakLC lstar ↔ IsWeakCoRC (lstarToBullet lstar) := isWeakLC_def lstar

/-- `lstar` is a weak LC-system on `V` iff `bulletOp (lstarToBullet lstar)` is a weak RC-system on
`Vᵒᵖ`. -/
theorem isWeakLC_iff_isWeakRC_op
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) :
    IsWeakLC lstar ↔ IsWeakRC (bulletOp (lstarToBullet lstar)) :=
  (isWeakLC_iff lstar).trans (isWeakCoRC_iff_isWeakRC_op _)

/-- A weak RLC-system combines a weak RC-system `star` and a weak LC-system `lstar` satisfying the
mutual inversion laws `(y ⋆ x) lstar (x ⋆ y) = x` and `(y lstar x) ⋆ (x lstar y) = x`. -/
class IsWeakRLC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) : Prop where
  /-- The right-cyclic part is a weak RC-system. -/
  weakRC : IsWeakRC star
  /-- The left-cyclic part is a weak LC-system. -/
  weakLC : IsWeakLC lstar
  /-- Compatibility: `(y ⋆ x) lstar (x ⋆ y) = x` whenever `x ⋆ y` is defined. -/
  rc_lc_compat : ∀ ⦃a b c d : V⦄ {x : a ⟶ b} {y : a ⟶ c} {xy : b ⟶ d} {yx : c ⟶ d},
    star x y = some ⟨d, xy⟩ → star y x = some ⟨d, yx⟩ → lstar yx xy = some (Quiver.Costar.mk x)
  /-- Compatibility: `(y lstar x) ⋆ (x lstar y) = x` whenever `x lstar y` is defined. -/
  lc_rc_compat : ∀ ⦃a b c w : V⦄ {x : a ⟶ c} {y : b ⟶ c} {xy : w ⟶ b} {yx : w ⟶ a},
    lstar x y = some ⟨w, xy⟩ → lstar y x = some ⟨w, yx⟩ → star yx xy = some (Quiver.Star.mk x)

end CyclicSystems

/-! ### Section 2: Unit Families and Unital Weak RC-Systems -/

section UnitFamilies

variable {V : Type u} [Quiver.{v} V]

/-- A family of loops `ε : ∀ a : V, a ⟶ a` is a unit family for `star` if `x ⋆ ε a = ε b`,
`ε a ⋆ x = x`, and `x ⋆ x = ε b` for every `x : a ⟶ b`. -/
structure IsUnitFamily
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop where
  /-- Right absorption: `x ⋆ ε a = ε b` for `x : a ⟶ b`. -/
  star_unit_right : ∀ ⦃a b : V⦄ (x : a ⟶ b), star x (ε a) = some (Quiver.Star.mk (ε b))
  /-- Left identity: `ε a ⋆ x = x` for `x : a ⟶ b`. -/
  star_unit_left : ∀ ⦃a b : V⦄ (x : a ⟶ b), star (ε a) x = some (Quiver.Star.mk x)
  /-- Self cancellation: `x ⋆ x = ε b` for `x : a ⟶ b`. -/
  star_self : ∀ ⦃a b : V⦄ (x : a ⟶ b), star x x = some (Quiver.Star.mk (ε b))

/-- Any two unit families for the same operation `star` coincide. -/
theorem IsUnitFamily.unique {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε₁ ε₂ : ∀ a : V, a ⟶ a} (h₁ : IsUnitFamily star ε₁) (h₂ : IsUnitFamily star ε₂) : ε₁ = ε₂ :=
  funext fun a ↦ eq_of_heq
    (Sigma.mk.inj (Option.some.inj ((h₁.star_self (ε₁ a)).symm.trans (h₂.star_self (ε₁ a))))).2

/-- `IsUnitEdge ε f` holds when `f : a ⟶ b` coincides in `Quiver.Star a` with `ε a`. -/
def IsUnitEdge (ε : ∀ a : V, a ⟶ a) ⦃a b : V⦄ (f : a ⟶ b) : Prop :=
  Quiver.Star.mk f = Quiver.Star.mk (ε a)

theorem isUnitEdge_def (ε : ∀ a : V, a ⟶ a) {a b : V} (f : a ⟶ b) :
    IsUnitEdge ε f ↔ Quiver.Star.mk f = Quiver.Star.mk (ε a) := Iff.rfl

@[simp, grind =] theorem isUnitEdge_iff (ε : ∀ a : V, a ⟶ a) {a b : V} (f : a ⟶ b) :
    IsUnitEdge ε f ↔ Quiver.Star.mk f = Quiver.Star.mk (ε a) := Iff.rfl

theorem isUnitEdge_self (ε : ∀ a : V, a ⟶ a) (a : V) : IsUnitEdge ε (ε a) := rfl

theorem isUnitEdge_loop_iff (ε : ∀ a : V, a ⟶ a) {a : V} (f : a ⟶ a) : IsUnitEdge ε f ↔ f = ε a :=
  ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ by subst h; rfl⟩

theorem IsUnitEdge.eq_endpoints {ε : ∀ a : V, a ⟶ a} {a b : V} {f : a ⟶ b}
    (hf : IsUnitEdge ε f) : a = b := (congrArg Sigma.fst hf).symm

/-- A weak RC-system is unital with respect to `ε` if it is a weak RC-system, `ε` is a unit
family, and `x ⋆ y = y ⋆ x = ε b` implies `x = y` for co-terminal co-initial arrows `x, y`. -/
structure IsUnitalWeakRC
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop where
  /-- Underlying weak RC-system axioms. -/
  weakRC : IsWeakRC star
  /-- Unit family axioms for `ε`. -/
  unitFamily : IsUnitFamily star ε
  /-- Antisymmetry of mutual unit reduction: `x ⋆ y = y ⋆ x = ε b → x = y`. -/
  eq_of_star_unit : ∀ ⦃a b : V⦄ (x y : a ⟶ b),
    star x y = some (Quiver.Star.mk (ε b)) → star y x = some (Quiver.Star.mk (ε b)) → x = y

/-- In a unital weak RC-system, if `star x y = some ⟨b₁, ε b₁⟩` and `star y x = some ⟨b₂, ε b₂⟩`
then `Quiver.Star.mk x = Quiver.Star.mk y`. -/
theorem IsUnitalWeakRC.star_mk_eq_of_unit
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε : ∀ a : V, a ⟶ a} (h : IsUnitalWeakRC star ε) {a b₁ b₂ : V}
    {x : a ⟶ b₁} {y : a ⟶ b₂} (hxy : star x y = some (Quiver.Star.mk (ε b₁)))
    (hyx : star y x = some (Quiver.Star.mk (ε b₂))) : Quiver.Star.mk x = Quiver.Star.mk y := by
  have hb : b₁ = b₂ := h.weakRC.target_eq hxy hyx; subst hb; rw [h.eq_of_star_unit x y hxy hyx]

/-- Star-level mutual unit reduction using `IsUnitEdge ε`. -/
theorem IsUnitalWeakRC.star_mk_eq_of_isUnitEdge
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε : ∀ a : V, a ⟶ a} (h : IsUnitalWeakRC star ε) {a b₁ b₂ : V}
    {x : a ⟶ b₁} {y : a ⟶ b₂} {xy : Quiver.Star b₁} {yx : Quiver.Star b₂}
    (hxy : star x y = some xy) (hyx : star y x = some yx)
    (h1 : IsUnitEdge ε xy.2) (h2 : IsUnitEdge ε yx.2) : Quiver.Star.mk x = Quiver.Star.mk y := by
  rcases xy with ⟨d₁, f₁⟩; rcases yx with ⟨d₂, f₂⟩
  obtain rfl : b₁ = d₁ := h1.eq_endpoints; obtain rfl : b₂ = d₂ := h2.eq_endpoints
  rw [(isUnitEdge_loop_iff ε f₁).mp h1] at hxy; rw [(isUnitEdge_loop_iff ε f₂).mp h2] at hyx
  exact h.star_mk_eq_of_unit hxy hyx

end UnitFamilies

/-! ### Section 3: Unital Completions (`UnitCompletion`) -/

section UnitCompletion

/-- Disjoint unit completion `Q ⊔ ℰ` of a quiver `V`: vertices wrap `V` via `UnitCompletion.of`
to keep the quiver structure isolated from `V`. -/
@[ext]
structure UnitCompletion (V : Type u) : Type u where
  of ::
  /-- Underlying vertex in `V`. -/
  val : V

namespace UnitCompletion

/-- Arrows of `UnitCompletion V`: original arrows `.orig f` together with one fresh loop `.unit`
at each vertex. -/
inductive Hom {V : Type u} [Quiver.{v} V] (a b : UnitCompletion V) : Type v
  | orig (f : a.val ⟶ b.val) : Hom a b
  | unit (h : a.val = b.val) : Hom a b

instance instQuiver {V : Type u} [Quiver.{v} V] : Quiver.{v} (UnitCompletion V) :=
  ⟨UnitCompletion.Hom⟩

variable {V : Type u} [Quiver.{v} V]

/-- The inserted unit loop at `a : UnitCompletion V`. -/
def unit (a : UnitCompletion V) : a ⟶ a := .unit rfl

/-- Predicate holding on inserted unit arrows and failing on original arrows. -/
def isUnit {a b : UnitCompletion V} : (a ⟶ b) → Prop | .orig _ => False | .unit _ => True

theorem orig_inj {a b : UnitCompletion V} {f g : a.val ⟶ b.val} :
    (Hom.orig f : a ⟶ b) = Hom.orig g ↔ f = g := ⟨fun h ↦ by cases h; rfl, by rintro rfl; rfl⟩

@[simp] theorem orig_ne_unit {a b : UnitCompletion V} (f : a.val ⟶ b.val) (h : a.val = b.val) :
    (Hom.orig f : a ⟶ b) ≠ Hom.unit h := fun heq ↦ by cases heq

@[simp] theorem unit_ne_orig {a b : UnitCompletion V} (h : a.val = b.val) (f : a.val ⟶ b.val) :
    (Hom.unit h : a ⟶ b) ≠ Hom.orig f := fun heq ↦ by cases heq

theorem unit_eq {a b : UnitCompletion V} (h₁ h₂ : a.val = b.val) :
    (Hom.unit h₁ : a ⟶ b) = Hom.unit h₂ := rfl

@[simp] theorem isUnit_orig {a b : UnitCompletion V} (f : a.val ⟶ b.val) :
    isUnit (Hom.orig f : a ⟶ b) ↔ False := Iff.rfl

@[simp] theorem isUnit_unit {a b : UnitCompletion V} (h : a.val = b.val) :
    isUnit (Hom.unit h : a ⟶ b) ↔ True := Iff.rfl

private lemma hom_eq_orig_or_unit {a b : UnitCompletion V} (x : a ⟶ b) :
    (∃ f : a.val ⟶ b.val, x = .orig f) ∨ (∃ h : a = b, x = h ▸ unit a) := by
  change Hom a b at x; cases x with
  | orig f => exact Or.inl ⟨f, rfl⟩
  | unit h => obtain rfl := UnitCompletion.ext h; exact Or.inr ⟨rfl, rfl⟩

theorem isUnit_iff_isUnitEdge {a b : UnitCompletion V} (f : a ⟶ b) :
    isUnit f ↔ IsUnitEdge (unit (V := V)) f := by
  rcases hom_eq_orig_or_unit f with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨False.elim, fun h ↦ ?_⟩
    obtain ⟨hba, heq⟩ := Sigma.mk.inj h; cases hba
    exact absurd (eq_of_heq heq) (orig_ne_unit g rfl)
  · exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩

section StarCompletion

variable (star₀ : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))

/-- Extended right-cyclic operation `star` on `UnitCompletion V` inserting fresh unit loops. -/
noncomputable def star ⦃a b c : UnitCompletion V⦄ (x : a ⟶ b) (y : a ⟶ c) :
    Option (Quiver.Star b) :=
  match x, y with
  | .unit h, y => some ⟨c, Quiver.homOfEq y (UnitCompletion.ext h) rfl⟩
  | .orig _, .unit _ => some ⟨b, unit b⟩
  | .orig f, .orig g =>
    let _ := Classical.propDecidable (Quiver.Star.mk f = Quiver.Star.mk g)
    if Quiver.Star.mk f = Quiver.Star.mk g then some ⟨b, unit b⟩
    else (star₀ f g).map fun r ↦ ⟨of r.1, .orig r.2⟩

@[simp] theorem star_unit_left (a : UnitCompletion V) {c : UnitCompletion V} (y : a ⟶ c) :
    star star₀ (unit a) y = some (Quiver.Star.mk y) := rfl

theorem star_unit_hom_left {a b c : UnitCompletion V} (h : a.val = b.val) (y : a ⟶ c) :
    star star₀ (.unit h) y = some ⟨c, Quiver.homOfEq y (UnitCompletion.ext h) rfl⟩ := rfl

@[simp] theorem star_unit_right {a b : UnitCompletion V} (x : a ⟶ b) :
    star star₀ x (unit a) = some (Quiver.Star.mk (unit b)) := by
  rcases hom_eq_orig_or_unit x with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem star_orig_unit_hom_right {a b c : UnitCompletion V}
    (f : a.val ⟶ b.val) (h : a.val = c.val) :
    star star₀ (.orig f) (.unit h) = some (Quiver.Star.mk (unit b)) := rfl

@[simp] theorem star_orig_self {a b : UnitCompletion V} (f : a.val ⟶ b.val) :
    star star₀ (.orig f) (.orig f) = some (Quiver.Star.mk (unit b)) := by
  dsimp [star]; split_ifs <;> first | rfl | contradiction

theorem star_orig_of_eq {a b c : UnitCompletion V} {f : a.val ⟶ b.val} {g : a.val ⟶ c.val}
    (heq : Quiver.Star.mk f = Quiver.Star.mk g) :
    star star₀ (.orig f) (.orig g) = some (Quiver.Star.mk (unit b)) := by
  dsimp [star]; split_ifs; rfl

theorem star_orig_of_ne {a b c : UnitCompletion V} {f : a.val ⟶ b.val} {g : a.val ⟶ c.val}
    (hne : Quiver.Star.mk f ≠ Quiver.Star.mk g) :
    star star₀ (.orig f) (.orig g) = (star₀ f g).map fun r ↦ ⟨of r.1, .orig r.2⟩ := by
  dsimp [star]; split_ifs <;> first | contradiction | rfl

/-- If `star (.orig f) (.orig g)` returns a unit arrow, then `f` and `g` already agree in
`Quiver.Star a.val`. -/
theorem eq_of_star_orig_isUnit {a b c : UnitCompletion V} {f : a.val ⟶ b.val} {g : a.val ⟶ c.val}
    {u : Quiver.Star b} (hu : star star₀ (.orig f) (.orig g) = some u) (his : isUnit u.2) :
    Quiver.Star.mk f = Quiver.Star.mk g := by
  classical
  by_contra hne; rw [star_orig_of_ne star₀ hne, Option.map_eq_some_iff] at hu
  obtain ⟨_, _, rfl⟩ := hu; exact his

/-- `UnitCompletion.unit` is a unit family for `UnitCompletion.star star₀`. -/
theorem isUnitFamily : IsUnitFamily (star star₀) (unit (V := V)) where
  star_unit_right _ _ x := star_unit_right star₀ x
  star_unit_left a _ := star_unit_left star₀ a
  star_self _ _ x := by rcases hom_eq_orig_or_unit x with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma star_self_unit {a b : UnitCompletion V} (x : a ⟶ b) :
    star star₀ x x = some ⟨b, unit b⟩ := (isUnitFamily star₀).star_self x

private lemma star_symm [IsWeakRC star₀] {a b c : UnitCompletion V}
    (x : a ⟶ b) (y : a ⟶ c) : (star star₀ x y).isSome ↔ (star star₀ y x).isSome := by
  classical
  rcases hom_eq_orig_or_unit x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hom_eq_orig_or_unit y with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hfg : Quiver.Star.mk f = Quiver.Star.mk g
    · simp [star_orig_of_eq star₀ hfg, star_orig_of_eq star₀ hfg.symm]
    · rw [star_orig_of_ne star₀ hfg, star_orig_of_ne star₀ (Ne.symm hfg)]
      simp [IsWeakRC.symm (star := star₀) f g]
  all_goals simp

private lemma star_target_eq [IsWeakRC star₀] {a b c : UnitCompletion V}
    {x : a ⟶ b} {y : a ⟶ c} {xy : Quiver.Star b} {yx : Quiver.Star c}
    (hxy : star star₀ x y = some xy) (hyx : star star₀ y x = some yx) : xy.1 = yx.1 := by
  classical
  rcases hom_eq_orig_or_unit x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hom_eq_orig_or_unit y with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hfg : Quiver.Star.mk f = Quiver.Star.mk g
    · rw [star_orig_of_eq star₀ hfg] at hxy; rw [star_orig_of_eq star₀ hfg.symm] at hyx
      cases hxy; cases hyx; exact UnitCompletion.ext (congrArg Sigma.fst hfg)
    · rw [star_orig_of_ne star₀ hfg, Option.map_eq_some_iff] at hxy
      rw [star_orig_of_ne star₀ (Ne.symm hfg), Option.map_eq_some_iff] at hyx
      obtain ⟨_, hxy₀, rfl⟩ := hxy; obtain ⟨_, hyx₀, rfl⟩ := hyx
      exact congrArg of (IsWeakRC.target_eq hxy₀ hyx₀)
  all_goals simp only [star_unit_left, star_unit_right, Option.some.injEq] at hxy hyx
            subst hxy hyx; rfl

private lemma star_exists_symm [IsWeakRC star₀] {a b c : UnitCompletion V}
    {x : a ⟶ b} {y : a ⟶ c} {xy : Quiver.Star b} (hxy : star star₀ x y = some xy) :
    ∃ yx : Quiver.Star c, star star₀ y x = some yx ∧ xy.1 = yx.1 := by
  obtain ⟨yx, hyx⟩ := Option.isSome_iff_exists.mp ((star_symm star₀ x y).mp (by rw [hxy]; rfl))
  exact ⟨yx, hyx, star_target_eq star₀ hxy hyx⟩

/-- Under weak RC-system and left-injectivity hypotheses on `star₀`, `UnitCompletion.star star₀`
is a weak RC-system. -/
instance instIsWeakRC [IsWeakRC star₀] [IsLeftInjectiveWeakRC star₀] :
    IsWeakRC (star star₀) where
  symm _ _ _ := star_symm star₀
  target_eq _ _ _ _ _ _ _ := star_target_eq star₀
  rc_law a b c d x y z xy xz lhs hxy hxz hlhs := by
    classical
    rcases hom_eq_orig_or_unit x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hom_eq_orig_or_unit y with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hom_eq_orig_or_unit z with ⟨h, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hfg : Quiver.Star.mk f = Quiver.Star.mk g
          · obtain ⟨hb, hf⟩ := Sigma.mk.inj hfg; obtain rfl := UnitCompletion.ext hb
            obtain rfl := eq_of_heq hf; rw [star_orig_self] at hxy; cases hxy
            rw [star_unit_left] at hlhs; cases hlhs
            exact ⟨xz, ⟨b, unit b⟩, xz, hxz, star_orig_self star₀ f, by rw [star_unit_left], rfl⟩
          · by_cases hfh : Quiver.Star.mk f = Quiver.Star.mk h
            · obtain ⟨hc, hf⟩ := Sigma.mk.inj hfh; obtain rfl := UnitCompletion.ext hc
              obtain rfl := eq_of_heq hf; rw [star_orig_self] at hxz; cases hxz
              rw [star_unit_right] at hlhs; cases hlhs
              obtain ⟨yx, hyx, ht⟩ := star_exists_symm star₀ hxy
              exact ⟨yx, yx, ⟨yx.1, unit yx.1⟩, hyx, hyx, star_self_unit star₀ yx.2, by rw [ht]⟩
            · by_cases hgh : Quiver.Star.mk g = Quiver.Star.mk h
              · obtain ⟨hc, hg⟩ := Sigma.mk.inj hgh; obtain rfl := UnitCompletion.ext hc
                obtain rfl := eq_of_heq hg; obtain rfl := Option.some.inj (hxy.symm.trans hxz)
                rw [star_self_unit] at hlhs; cases hlhs
                obtain ⟨yx, hyx, ht⟩ := star_exists_symm star₀ hxy
                exact ⟨⟨c, unit c⟩, yx, ⟨yx.1, unit yx.1⟩, star_orig_self star₀ g, hyx,
                  star_unit_right star₀ yx.2, by rw [ht]⟩
              · rw [star_orig_of_ne star₀ hfg, Option.map_eq_some_iff] at hxy
                rw [star_orig_of_ne star₀ hfh, Option.map_eq_some_iff] at hxz
                obtain ⟨⟨_, xy2⟩, hxy₀, rfl⟩ := hxy; obtain ⟨⟨_, xz2⟩, hxz₀, rfl⟩ := hxz
                have hne1 : Quiver.Star.mk xy2 ≠ Quiver.Star.mk xz2 := fun eq ↦ by
                  obtain ⟨rfl, hx⟩ := Sigma.mk.inj eq; obtain rfl := eq_of_heq hx
                  exact hgh (IsLeftInjectiveWeakRC.left_inj f hxy₀ hxz₀)
                rw [star_orig_of_ne star₀ hne1, Option.map_eq_some_iff] at hlhs
                obtain ⟨⟨_, _⟩, hlhs₀, rfl⟩ := hlhs
                obtain ⟨⟨yz1, yz2⟩, ⟨yx1, yx2⟩, ⟨r1, r2⟩, hyz₀, hyx₀, hrhs₀, heq⟩ :=
                  IsWeakRC.rc_law hxy₀ hxz₀ hlhs₀
                have hne2 : Quiver.Star.mk yx2 ≠ Quiver.Star.mk yz2 := fun eq ↦ by
                  obtain ⟨rfl, hy⟩ := Sigma.mk.inj eq; obtain rfl := eq_of_heq hy
                  exact hfh (IsLeftInjectiveWeakRC.left_inj g hyx₀ hyz₀)
                refine ⟨⟨of yz1, .orig yz2⟩, ⟨of yx1, .orig yx2⟩, ⟨of r1, .orig r2⟩,
                  by rw [star_orig_of_ne star₀ hgh, hyz₀]; rfl,
                  by rw [star_orig_of_ne star₀ (Ne.symm hfg), hyx₀]; rfl,
                  by rw [star_orig_of_ne star₀ hne2, hrhs₀]; rfl, ?_⟩
                obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp heq
                dsimp at h1 h2 h3; subst h1 h2; rw [eq_of_heq h3]
        · rw [star_unit_right] at hxz; cases hxz; rw [star_unit_right] at hlhs; cases hlhs
          obtain ⟨yx, hyx, ht⟩ := star_exists_symm star₀ hxy
          exact ⟨⟨c, unit c⟩, yx, ⟨yx.1, unit yx.1⟩, star_unit_right star₀ (.orig g), hyx,
            star_unit_right star₀ yx.2, by rw [ht]⟩
      · rw [star_unit_right] at hxy; cases hxy; rw [star_unit_left] at hlhs; cases hlhs
        exact ⟨⟨d, z⟩, ⟨b, .orig f⟩, xz, star_unit_left star₀ _ z,
          star_unit_left star₀ _ (.orig f), hxz, rfl⟩
    · rw [star_unit_left] at hxy hxz; cases hxy; cases hxz
      exact ⟨lhs, ⟨c, unit c⟩, lhs, hlhs, star_unit_right star₀ y, by rw [star_unit_left], rfl⟩

/-- `UnitCompletion.star star₀` is a unital weak RC-system whenever `star₀` is a left-injective
weak RC-system. -/
theorem isUnitalWeakRC [IsWeakRC star₀] [IsLeftInjectiveWeakRC star₀] :
    IsUnitalWeakRC (star star₀) (unit (V := V)) where
  weakRC := inferInstance
  unitFamily := isUnitFamily star₀
  eq_of_star_unit a b x y hxy hyx := by
    rcases hom_eq_orig_or_unit x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hom_eq_orig_or_unit y with ⟨g, rfl⟩ | ⟨h, rfl⟩
    · rw [eq_of_heq (Sigma.mk.inj (eq_of_star_orig_isUnit star₀ hxy (by simp [isUnit, unit]))).2]
    · obtain rfl := h; rw [star_unit_left] at hyx
      exact absurd (eq_of_heq (Sigma.mk.inj (Option.some.inj hyx)).2) (orig_ne_unit f rfl)
    · rw [star_unit_left] at hxy
      exact absurd (eq_of_heq (Sigma.mk.inj (Option.some.inj hxy)).2) (orig_ne_unit g rfl)
    · rfl

/-- Corollary of `UnitCompletion.isUnitalWeakRC` for left-non-degenerate weak RC-systems. -/
theorem isUnitalWeakRC_of_leftNondegenerate
    [IsWeakRC star₀] [IsLeftNondegenerateWeakRC star₀] :
    IsUnitalWeakRC (star star₀) (unit (V := V)) := isUnitalWeakRC star₀

end StarCompletion

section CoStarCompletion

variable (bullet₀ : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a))

/-- Dual co-RC completion operation `bullet` on `UnitCompletion V`. -/
noncomputable def bullet ⦃a b c : UnitCompletion V⦄ (x : a ⟶ c) (y : b ⟶ c) :
    Option (Quiver.Costar a) :=
  match x, y with
  | .unit h, y => some ⟨b, Quiver.homOfEq y rfl (UnitCompletion.ext h.symm)⟩
  | .orig _, .unit _ => some ⟨a, unit a⟩
  | .orig f, .orig g =>
    let _ := Classical.propDecidable (Quiver.Costar.mk f = Quiver.Costar.mk g)
    if Quiver.Costar.mk f = Quiver.Costar.mk g then some ⟨a, unit a⟩
    else (bullet₀ f g).map fun r ↦ ⟨of r.1, .orig r.2⟩

@[simp] theorem bullet_unit_left (a : UnitCompletion V) {b : UnitCompletion V} (y : b ⟶ a) :
    bullet bullet₀ (unit a) y = some (Quiver.Costar.mk y) := rfl

@[simp] theorem bullet_unit_right {a c : UnitCompletion V} (x : a ⟶ c) :
    bullet bullet₀ x (unit c) = some (Quiver.Costar.mk (unit a)) := by
  rcases hom_eq_orig_or_unit x with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

@[simp] theorem bullet_orig_self {a c : UnitCompletion V} (f : a.val ⟶ c.val) :
    bullet bullet₀ (.orig f) (.orig f) = some (Quiver.Costar.mk (unit a)) := by
  dsimp [bullet]; split_ifs <;> first | rfl | contradiction

theorem bullet_orig_of_ne {a b c : UnitCompletion V} {f : a.val ⟶ c.val} {g : b.val ⟶ c.val}
    (hne : Quiver.Costar.mk f ≠ Quiver.Costar.mk g) :
    bullet bullet₀ (.orig f) (.orig g) = (bullet₀ f g).map fun r ↦ ⟨of r.1, .orig r.2⟩ := by
  dsimp [bullet]; split_ifs <;> first | contradiction | rfl

private abbrev toOpObj (a : (UnitCompletion V)ᵒᵖ) : UnitCompletion Vᵒᵖ :=
  of (Opposite.op a.unop.val)

private def toOpHom ⦃a b : (UnitCompletion V)ᵒᵖ⦄ (f : a ⟶ b) : toOpObj a ⟶ toOpObj b :=
  match (f.unop : Hom b.unop a.unop) with
  | .orig g => .orig g.op | .unit h => .unit (congrArg Opposite.op h.symm)

private def invOpHom ⦃a b : (UnitCompletion V)ᵒᵖ⦄ (f : toOpObj a ⟶ toOpObj b) : a ⟶ b :=
  match f with
  | .orig g => Quiver.Hom.op (.orig g.unop)
  | .unit h => Quiver.Hom.op (.unit (congrArg Opposite.unop h.symm))

private lemma bulletOp_bullet_eq_star {a b c : (UnitCompletion V)ᵒᵖ} (x : a ⟶ b) (y : a ⟶ c) :
    (bulletOp (bullet bullet₀) x y).map (fun r ↦ ⟨toOpObj r.1, toOpHom r.2⟩) =
      star (bulletOp bullet₀) (toOpHom x) (toOpHom y) := by
  classical
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  rcases hom_eq_orig_or_unit x.unop with ⟨fx, hx⟩ | ⟨hxu, hx⟩
  · obtain rfl : x = Quiver.Hom.op (Hom.orig fx) := Quiver.Hom.unop_inj hx
    rcases hom_eq_orig_or_unit y.unop with ⟨fy, hy⟩ | ⟨hyu, hy⟩
    · obtain rfl : y = Quiver.Hom.op (Hom.orig fy) := Quiver.Hom.unop_inj hy
      by_cases hfg : Quiver.Costar.mk fx = Quiver.Costar.mk fy
      · obtain rfl := UnitCompletion.ext (Sigma.mk.inj hfg).1
        obtain rfl := eq_of_heq (Sigma.mk.inj hfg).2
        change _ = star (bulletOp bullet₀) (Hom.orig fx.op) (Hom.orig fx.op)
        rw [star_orig_self]; simp [bulletOp_apply]; rfl
      · have hfg' : Quiver.Star.mk fx.op ≠ Quiver.Star.mk fy.op := fun h ↦ hfg (by
          obtain rfl := UnitCompletion.ext (Opposite.op_injective (Sigma.mk.inj h).1)
          rw [Quiver.Hom.op_inj (eq_of_heq (Sigma.mk.inj h).2)])
        change _ = star (bulletOp bullet₀) (Hom.orig fx.op) (Hom.orig fy.op)
        rw [star_orig_of_ne (bulletOp bullet₀) hfg']
        simp only [bulletOp_apply, Quiver.Hom.unop_op, bullet_orig_of_ne bullet₀ hfg,
          Option.map_map]; cases bullet₀ fx fy <;> rfl
    · obtain rfl : c = a := hyu; obtain rfl : y = Quiver.Hom.op (unit c) := Quiver.Hom.unop_inj hy
      change _ = star (bulletOp bullet₀) (Hom.orig fx.op) (unit (toOpObj (op c)))
      rw [star_unit_right]; simp [bulletOp_apply]; rfl
  · obtain rfl : b = a := hxu; obtain rfl : x = Quiver.Hom.op (unit b) := Quiver.Hom.unop_inj hx
    change _ = star (bulletOp bullet₀) (unit (toOpObj (op b))) (toOpHom y)
    rw [star_unit_left]; simp [bulletOp_apply]

/-- Under weak co-RC-system and left-injectivity hypotheses on `bullet₀`, `UnitCompletion.bullet`
is a weak co-RC-system (proved via `Opposite` duality from `UnitCompletion.instIsWeakRC`). -/
instance instIsWeakCoRC [IsWeakCoRC bullet₀] [IsLeftInjectiveWeakCoRC bullet₀] :
    IsWeakCoRC (bullet bullet₀) := by
  have : IsWeakRC (bulletOp bullet₀) := (isWeakCoRC_iff_isWeakRC_op bullet₀).mp inferInstance
  have : IsLeftInjectiveWeakRC (bulletOp bullet₀) :=
    (isLeftInjectiveWeakCoRC_iff_op bullet₀).mp inferInstance
  rw [isWeakCoRC_iff_isWeakRC_op]
  refine isWeakRC_of_quiverEquiv toOpObj
    (fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ h ↦ by obtain rfl := Opposite.op_injective (congrArg val h); rfl)
    toOpHom invOpHom (fun ⟨⟨v₁⟩⟩ ⟨⟨v₂⟩⟩ f ↦ by
      rcases hom_eq_orig_or_unit f.unop with ⟨_, hg⟩ | ⟨hu, hg⟩
      · rw [Quiver.Hom.unop_inj hg]; rfl
      · obtain rfl : v₂ = v₁ := congrArg val hu; rw [Quiver.Hom.unop_inj hg]; rfl)
    (fun _ _ _ x y ↦ bulletOp_bullet_eq_star bullet₀ x y) inferInstance

/-- Corollary of `UnitCompletion.instIsWeakCoRC` for left-non-degenerate weak co-RC-systems. -/
theorem isWeakCoRC_of_leftNondegenerate
    [IsWeakCoRC bullet₀] [IsLeftNondegenerateWeakCoRC bullet₀] :
    IsWeakCoRC (bullet bullet₀) := instIsWeakCoRC bullet₀

/-- Dual mutual unit cancellation for `UnitCompletion.bullet`. -/
theorem eq_of_bullet_unit {a b : UnitCompletion V} (x y : a ⟶ b)
    (hxy : bullet bullet₀ x y = some (Quiver.Costar.mk (unit a)))
    (hyx : bullet bullet₀ y x = some (Quiver.Costar.mk (unit a))) : x = y := by
  classical
  rcases hom_eq_orig_or_unit x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hom_eq_orig_or_unit y with ⟨g, rfl⟩ | ⟨h, rfl⟩
  · by_cases hfg : Quiver.Costar.mk f = Quiver.Costar.mk g
    · rw [eq_of_heq (Sigma.mk.inj hfg).2]
    · rw [bullet_orig_of_ne bullet₀ hfg, Option.map_eq_some_iff] at hxy
      obtain ⟨⟨r1, r2⟩, _, heq⟩ := hxy; obtain ⟨h1, h2⟩ := Sigma.mk.inj heq
      have hr1 : r1 = a.val := congrArg val h1; dsimp at hr1 h2; subst hr1
      exact absurd (eq_of_heq h2) (orig_ne_unit r2 rfl)
  · obtain rfl := h; rw [bullet_unit_left] at hyx
    exact absurd (eq_of_heq (Sigma.mk.inj (Option.some.inj hyx)).2) (orig_ne_unit f rfl)
  · rw [bullet_unit_left] at hxy
    exact absurd (eq_of_heq (Sigma.mk.inj (Option.some.inj hxy)).2) (orig_ne_unit g rfl)
  · rfl

end CoStarCompletion

end UnitCompletion

end UnitCompletion

/-! ### Section 4: Path Grid Extension `(Path Q, ⋆)` -/

section PathGrid

variable {V : Type u} [Quiver.{v} V]
variable (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))

/-- Elementary square completion of two co-initial arrows in a weak RC-system. -/
def starSquare [IsWeakRC star] {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    Option (Σ d : V, (c ⟶ d) × (b ⟶ d)) :=
  match h_xy : star x y with
  | none => none
  | some xy => match h_yx : star y x with
    | none => none
    | some yx => some ⟨xy.1, Quiver.homOfEq yx.2 rfl (IsWeakRC.target_eq h_xy h_yx).symm, xy.2⟩

private lemma starSquare_eq_some [IsWeakRC star] {a b c d : V}
    {x : a ⟶ b} {y : a ⟶ c} {xy : b ⟶ d} {yx : c ⟶ d}
    (h_xy : star x y = some ⟨d, xy⟩) (h_yx : star y x = some ⟨d, yx⟩) :
    starSquare star x y = some ⟨d, yx, xy⟩ := by
  dsimp [starSquare]; split <;> rename_i h <;> rw [h_xy] at h; · cases h
  obtain rfl := Option.some.inj h; split <;> rename_i h' <;> rw [h_yx] at h'; · cases h'
  obtain rfl := Option.some.inj h'; rfl

private lemma starSquare_eq_none [IsWeakRC star] {a b c : V} {x : a ⟶ b} {y : a ⟶ c}
    (h_xy : star x y = none) : starSquare star x y = none := by
  dsimp [starSquare]; split <;> first | rfl | (rename_i _ h; rw [h_xy] at h; cases h)

private lemma starSquare_eq_some_iff [IsWeakRC star] {a b c d : V}
    {x : a ⟶ b} {y : a ⟶ c} {yx : c ⟶ d} {xy : b ⟶ d} :
    starSquare star x y = some ⟨d, yx, xy⟩ ↔
      star x y = some ⟨d, xy⟩ ∧ star y x = some ⟨d, yx⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ starSquare_eq_some star h1 h2⟩
  dsimp [starSquare] at h; split at h; · cases h
  rename_i xy₀ h_xy; split at h; · cases h
  rename_i yx₀ h_yx; cases h; have ht := IsWeakRC.target_eq h_xy h_yx
  rcases xy₀ with ⟨_, _⟩; rcases yx₀ with ⟨_, _⟩; dsimp at ht; subst ht; exact ⟨h_xy, h_yx⟩

private lemma starSquare_symm [IsWeakRC star] {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    starSquare star x y = (starSquare star y x).map fun ⟨d, yx, xy⟩ ↦ ⟨d, xy, yx⟩ := by
  cases h_xy : star x y with
  | none => cases h_yx : star y x with
    | none => rw [starSquare_eq_none star h_xy, starSquare_eq_none star h_yx]; rfl
    | some _ => have hs := (IsWeakRC.symm (star := star) y x).mp (by rw [h_yx]; rfl)
                rw [h_xy] at hs; cases hs
  | some xy =>
    obtain ⟨yx, h_yx, heq⟩ := IsWeakRC.exists_symm h_xy
    rcases xy with ⟨_, _⟩; rcases yx with ⟨_, _⟩; dsimp at heq; subst heq
    rw [starSquare_eq_some star h_xy h_yx, starSquare_eq_some star h_yx h_xy]; rfl

/-- Single-step column extension of an arrow `e : a ⟶ b` across a path `q : Quiver.Path a c`. -/
def pathStep [IsWeakRC star] {a b : V} (e : a ⟶ b) :
    ∀ {c : V}, Quiver.Path a c → Option (Σ d : V, (c ⟶ d) × Quiver.Path b d)
  | _, .nil => some ⟨b, e, .nil⟩
  | _, .cons q f => (pathStep e q).bind fun ⟨_, e', r⟩ ↦
      (starSquare star e' f).map fun ⟨d, e'', f'⟩ ↦ ⟨d, e'', r.cons f'⟩

@[simp] theorem pathStep_nil [IsWeakRC star] {a b : V} (e : a ⟶ b) :
    pathStep star e (.nil : Quiver.Path a a) = some ⟨b, e, .nil⟩ := rfl

theorem pathStep_cons_some [IsWeakRC star] {a b c₁ c₂ v d : V}
    {e : a ⟶ b} {q : Quiver.Path a c₁} {f : c₁ ⟶ c₂} {e' : c₁ ⟶ v} {r : Quiver.Path b v}
    {xy : v ⟶ d} {yx : c₂ ⟶ d} (hq : pathStep star e q = some ⟨v, e', r⟩)
    (h_ef : star e' f = some ⟨d, xy⟩) (h_fe : star f e' = some ⟨d, yx⟩) :
    pathStep star e (q.cons f) = some ⟨d, yx, r.cons xy⟩ := by
  dsimp [pathStep]; rw [hq, Option.bind_some, starSquare_eq_some star h_ef h_fe]; rfl

theorem pathStep_length [IsWeakRC star] {a b c d : V} {e : a ⟶ b}
    {q : Quiver.Path a c} {e' : c ⟶ d} {r : Quiver.Path b d}
    (h : pathStep star e q = some ⟨d, e', r⟩) : r.length = q.length := by
  induction q generalizing d with
  | nil => obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h; rfl
  | cons q' f ih =>
    dsimp [pathStep] at h; rcases hq' : pathStep star e q' with _ | ⟨_, _, _⟩; · simp [hq'] at h
    simp only [hq', Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, _, heq⟩ := h; cases heq; simp [ih hq']

/-- Associativity of `pathStep` with respect to path concatenation. -/
theorem pathStep_comp [IsWeakRC star] {a b c₁ c₂ : V} (e : a ⟶ b)
    (q₁ : Quiver.Path a c₁) (q₂ : Quiver.Path c₁ c₂) :
    pathStep star e (q₁.comp q₂) = (pathStep star e q₁).bind fun ⟨_, e', r₁⟩ ↦
      (pathStep star e' q₂).map fun ⟨d, e'', r₂⟩ ↦ ⟨d, e'', r₁.comp r₂⟩ := by
  induction q₂ with
  | nil => simp only [Quiver.Path.comp_nil]; cases pathStep star e q₁ <;> simp [pathStep]
  | cons q₂' f ih =>
    rw [Quiver.Path.comp_cons, pathStep, ih]
    rcases pathStep star e q₁ with _ | ⟨_, e', _⟩; · rfl
    simp only [Option.bind_some, pathStep]
    rcases pathStep star e' q₂' with _ | ⟨_, e'', _⟩; · rfl
    simp only [Option.map_some, Option.bind_some]; cases starSquare star e'' f <;> rfl

/-- Full grid extension `(p, q) ↦ (d, p ⋆ q, q ⋆ p)` of `star` to co-initial paths `p` and `q`.
-/
def pathGrid [IsWeakRC star] {a : V} :
    ∀ {b c : V}, Quiver.Path a b → Quiver.Path a c →
      Option (Σ d : V, Quiver.Path b d × Quiver.Path c d)
  | _, _, .nil, q => some ⟨_, q, .nil⟩
  | _, _, .cons p e, q => (pathGrid p q).bind fun ⟨_, r, s⟩ ↦
      (pathStep star e r).map fun ⟨d, e', r'⟩ ↦ ⟨d, r', s.cons e'⟩

theorem pathGrid_nil_nil [IsWeakRC star] (a : V) :
    pathGrid star (.nil : Quiver.Path a a) (.nil : Quiver.Path a a) = some ⟨a, .nil, .nil⟩ := rfl

@[simp] theorem pathGrid_nil_left [IsWeakRC star] {a c : V} (q : Quiver.Path a c) :
    pathGrid star (.nil : Quiver.Path a a) q = some ⟨c, q, .nil⟩ := rfl

@[simp] theorem pathGrid_nil_right [IsWeakRC star] {a b : V} (p : Quiver.Path a b) :
    pathGrid star p (.nil : Quiver.Path a a) = some ⟨b, .nil, p⟩ := by
  induction p with | nil => rfl | cons p' e ih => simp [pathGrid, ih]

theorem pathGrid_toPath_left [IsWeakRC star] {a b c : V} (e : a ⟶ b) (q : Quiver.Path a c) :
    pathGrid star e.toPath q = (pathStep star e q).map fun ⟨d, e', r⟩ ↦ ⟨d, r, e'.toPath⟩ := by
  dsimp [Quiver.Hom.toPath, pathGrid]

theorem pathGrid_toPath_right [IsWeakRC star] {a b c : V} (p : Quiver.Path a b) (g : a ⟶ c) :
    pathGrid star p g.toPath = (pathStep star g p).map fun ⟨d, g', r⟩ ↦ ⟨d, g'.toPath, r⟩ := by
  induction p with | nil => rfl | cons p' f ih =>
    dsimp [pathGrid]; rw [ih]; rcases hp' : pathStep star g p' with _ | ⟨_, f', r⟩
    · simp [pathStep, hp']
    · simp only [Option.map_some, Option.bind_some, pathStep, hp', Quiver.Hom.toPath]
      rw [starSquare_symm star f f']; cases starSquare star f' f <;> rfl

theorem pathGrid_toPath_toPath_eq [IsWeakRC star] {a b c d : V}
    {e : a ⟶ b} {f : a ⟶ c} {xy : b ⟶ d} {yx : c ⟶ d}
    (h_ef : star e f = some ⟨d, xy⟩) (h_fe : star f e = some ⟨d, yx⟩) :
    pathGrid star e.toPath f.toPath = some ⟨d, xy.toPath, yx.toPath⟩ := by
  rw [pathGrid_toPath_left]; dsimp only [Quiver.Hom.toPath]
  rw [pathStep_cons_some star (pathStep_nil star e) h_ef h_fe]; rfl

theorem pathGrid_length [IsWeakRC star] {a b c d : V}
    {p : Quiver.Path a b} {q : Quiver.Path a c} {pq : Quiver.Path b d} {qp : Quiver.Path c d}
    (h : pathGrid star p q = some ⟨d, pq, qp⟩) : pq.length = q.length ∧ qp.length = p.length := by
  induction p generalizing d with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons p' e ih =>
    dsimp [pathGrid] at h; rcases hp' : pathGrid star p' q with _ | ⟨_, _, _⟩; · simp [hp'] at h
    simp only [hp', Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, hstep, rfl, rfl, rfl⟩ := h; obtain ⟨hr, hs⟩ := ih hp'
    exact ⟨(pathStep_length star hstep).trans hr, by simp [hs]⟩

/-- Left associativity of `pathGrid`: `(p₁.comp p₂)` acts sequentially on grids. -/
theorem pathGrid_comp_left [IsWeakRC star] {a b c d : V}
    (p₁ : Quiver.Path a b) (p₂ : Quiver.Path b c) (q : Quiver.Path a d) :
    pathGrid star (p₁.comp p₂) q = (pathGrid star p₁ q).bind fun ⟨_, r₁, s₁⟩ ↦
      (pathGrid star p₂ r₁).map fun ⟨e, r₂, s₂⟩ ↦ ⟨e, r₂, s₁.comp s₂⟩ := by
  induction p₂ with
  | nil => simp only [Quiver.Path.comp_nil]; cases pathGrid star p₁ q <;> simp [pathGrid]
  | cons p₂' f ih =>
    rw [Quiver.Path.comp_cons, pathGrid, ih]; rcases pathGrid star p₁ q with _ | ⟨_, r₁, _⟩
    · rfl
    · simp only [Option.bind_some, pathGrid]; rcases pathGrid star p₂' r₁ with _ | ⟨_, r₂', _⟩
      · rfl
      · simp only [Option.map_some, Option.bind_some]; cases pathStep star f r₂' <;> rfl

/-- Right associativity of `pathGrid`: `q₁.comp q₂` splits vertically across grids. -/
theorem pathGrid_comp_right [IsWeakRC star] {a b c₁ c₂ : V}
    (p : Quiver.Path a b) (q₁ : Quiver.Path a c₁) (q₂ : Quiver.Path c₁ c₂) :
    pathGrid star p (q₁.comp q₂) = (pathGrid star p q₁).bind fun ⟨_, r₁, s₁⟩ ↦
      (pathGrid star s₁ q₂).map fun ⟨d, r₂, s₂⟩ ↦ ⟨d, r₁.comp r₂, s₂⟩ := by
  induction p with | nil => simp [pathGrid] | cons p' f ih =>
    dsimp [pathGrid]; rw [ih]; rcases hp' : pathGrid star p' q₁ with _ | ⟨_, r₁, s₁⟩; · rfl
    simp only [Option.bind_some]; rcases hsq : pathGrid star s₁ q₂ with _ | ⟨_, r₂, _⟩
    · cases pathStep star f r₁ <;> simp [pathGrid, hsq]
    · simp only [Option.map_some, Option.bind_some, pathStep_comp]
      rcases pathStep star f r₁ with _ | ⟨_, f', _⟩; · rfl
      simp only [Option.map_some, Option.bind_some, pathGrid, hsq]
      cases pathStep star f' r₂ <;> rfl

/-- Symmetry of `pathGrid`: swapping inputs swaps the two output paths. -/
theorem pathGrid_symm [IsWeakRC star] {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path a c) :
    pathGrid star p q = (pathGrid star q p).map fun ⟨d, r, s⟩ ↦ ⟨d, s, r⟩ := by
  induction p with | nil => rw [pathGrid_nil_left, pathGrid_nil_right]; rfl | cons p' f ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons, pathGrid_comp_left, pathGrid_comp_right, ih]
    rcases pathGrid star q p' with _ | ⟨_, _, r⟩; · rfl
    simp only [Option.map_some, Option.bind_some, pathGrid_toPath_left, pathGrid_toPath_right]
    cases pathStep star f r <;> rfl

theorem pathGrid_symm_some [IsWeakRC star] {a b c d : V}
    {p : Quiver.Path a b} {q : Quiver.Path a c} {r : Quiver.Path b d} {s : Quiver.Path c d}
    (h : pathGrid star p q = some ⟨d, r, s⟩) : pathGrid star q p = some ⟨d, s, r⟩ := by
  have hs := pathGrid_symm star q p; rw [h, Option.map_some] at hs; exact hs

/-- Path star operation `p ⋆ q` extracted from `pathGrid star p q`. -/
def pathStar [IsWeakRC star] {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path a c) :
    Option (Quiver.PathStar b) := (pathGrid star p q).map fun r ↦ ⟨r.1, r.2.1⟩

theorem pathStar_def [IsWeakRC star] {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path a c) :
    pathStar star p q = (pathGrid star p q).map fun r ↦ ⟨r.1, r.2.1⟩ := rfl

theorem pathStar_nil_nil [IsWeakRC star] (a : V) :
    pathStar star (.nil : Quiver.Path a a) (.nil : Quiver.Path a a) = some ⟨a, .nil⟩ := rfl

@[simp] theorem pathStar_nil_left [IsWeakRC star] {a c : V} (q : Quiver.Path a c) :
    pathStar star (.nil : Quiver.Path a a) q = some ⟨c, q⟩ := rfl

@[simp] theorem pathStar_nil_right [IsWeakRC star] {a b : V} (p : Quiver.Path a b) :
    pathStar star p (.nil : Quiver.Path a a) = some ⟨b, .nil⟩ := by simp [pathStar]

theorem pathStar_toPath [IsWeakRC star] {a b c : V} (e : a ⟶ b) (f : a ⟶ c) :
    pathStar star e.toPath f.toPath = (star e f).map fun r ↦ ⟨r.1, r.2.toPath⟩ := by
  rw [pathStar, pathGrid_toPath_left]; cases h_ef : star e f with
  | none => dsimp [Quiver.Hom.toPath, pathStep]; rw [starSquare_eq_none star h_ef]; rfl
  | some xy =>
    obtain ⟨⟨_, _⟩, h_fe, heq⟩ := IsWeakRC.exists_symm h_ef; dsimp at heq; subst heq
    dsimp only [Quiver.Hom.toPath]
    rw [pathStep_cons_some star (pathStep_nil star e) h_ef h_fe]; rfl

theorem pathStar_length [IsWeakRC star] {a b c : V}
    {p : Quiver.Path a b} {q : Quiver.Path a c} {pq : Quiver.PathStar b}
    (h : pathStar star p q = some pq) : pq.2.length = q.length := by
  obtain ⟨⟨_, _, _⟩, hg, rfl⟩ := Option.map_eq_some_iff.mp h; exact (pathGrid_length star hg).1

theorem pathStar_isSome_symm [IsWeakRC star] {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    (pathStar star p q).isSome ↔ (pathStar star q p).isSome := by
  simp [pathStar, pathGrid_symm star p q]

theorem pathStar_target_eq [IsWeakRC star] {a b c : V}
    {p : Quiver.Path a b} {q : Quiver.Path a c} {pq : Quiver.PathStar b} {qp : Quiver.PathStar c}
    (hpq : pathStar star p q = some pq) (hqp : pathStar star q p = some qp) : pq.1 = qp.1 := by
  obtain ⟨⟨_, _, _⟩, h₁, rfl⟩ := Option.map_eq_some_iff.mp hpq
  obtain ⟨⟨_, _, _⟩, h₂, rfl⟩ := Option.map_eq_some_iff.mp hqp
  rw [pathGrid_symm_some star h₁] at h₂; exact congrArg Sigma.fst (Option.some.inj h₂)

theorem pathStar_comp_left [IsWeakRC star] {a b c d : V}
    (p₁ : Quiver.Path a b) (p₂ : Quiver.Path b c) (q : Quiver.Path a d) :
    pathStar star (p₁.comp p₂) q =
      (pathStar star p₁ q).bind fun pq₁ ↦ pathStar star p₂ pq₁.2 := by
  rw [pathStar, pathGrid_comp_left, pathStar]; rcases pathGrid star p₁ q with _ | ⟨_, r₁, _⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some, pathStar]; cases pathGrid star p₂ r₁ <;> rfl

theorem pathStar_comp_right [IsWeakRC star] {a b c₁ c₂ : V}
    (p : Quiver.Path a b) (q₁ : Quiver.Path a c₁) (q₂ : Quiver.Path c₁ c₂) :
    pathStar star p (q₁.comp q₂) = (pathGrid star p q₁).bind fun ⟨_, r₁, s₁⟩ ↦
      (pathStar star s₁ q₂).map fun r₂ ↦ ⟨r₂.1, r₁.comp r₂.2⟩ := by
  rw [pathStar, pathGrid_comp_right]; rcases pathGrid star p q₁ with _ | ⟨_, _, s₁⟩; · rfl
  simp only [Option.bind_some, pathStar]; cases pathGrid star s₁ q₂ <;> rfl

private lemma pathGrid_toPath_toPath_inv [IsWeakRC star] {a b c v : V}
    {x : a ⟶ b} {y : a ⟶ c} {p₁ : Quiver.Path b v} {p₂ : Quiver.Path c v}
    (h : pathGrid star x.toPath y.toPath = some ⟨v, p₁, p₂⟩) :
    ∃ (xy : b ⟶ v) (yx : c ⟶ v), star x y = some ⟨v, xy⟩ ∧ star y x = some ⟨v, yx⟩ ∧
      p₁ = xy.toPath ∧ p₂ = yx.toPath := by
  rw [pathGrid_toPath_left] at h
  obtain ⟨⟨_, _, _⟩, hstep, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
  dsimp [Quiver.Hom.toPath, pathStep] at hstep
  obtain ⟨⟨_, yx'', xy''⟩, hsq, heq2⟩ := Option.map_eq_some_iff.mp hstep; cases heq2
  obtain ⟨h_xy, h_yx⟩ := (starSquare_eq_some_iff star).mp hsq
  exact ⟨xy'', yx'', h_xy, h_yx, rfl, rfl⟩

private lemma pathGrid_comp_left_some [IsWeakRC star] {a b c d v : V}
    {p₁ : Quiver.Path a b} {p₂ : Quiver.Path b c} {q : Quiver.Path a d}
    {r : Quiver.Path c v} {s : Quiver.Path d v}
    (h : pathGrid star (p₁.comp p₂) q = some ⟨v, r, s⟩) :
    ∃ (v₁ : V) (r₁ : Quiver.Path b v₁) (s₁ : Quiver.Path d v₁) (s₂ : Quiver.Path v₁ v),
      pathGrid star p₁ q = some ⟨v₁, r₁, s₁⟩ ∧ pathGrid star p₂ r₁ = some ⟨v, r, s₂⟩ ∧
      s = s₁.comp s₂ := by
  rw [pathGrid_comp_left, Option.bind_eq_some_iff] at h; obtain ⟨⟨v₁, r₁, s₁⟩, h₁, h₂⟩ := h
  obtain ⟨⟨_, _, s₂⟩, h₃, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp h₂
  exact ⟨v₁, r₁, s₁, s₂, h₁, h₃, rfl⟩

private lemma pathGrid_comp_right_some [IsWeakRC star] {a b c₁ c₂ v : V}
    {p : Quiver.Path a b} {q₁ : Quiver.Path a c₁} {q₂ : Quiver.Path c₁ c₂}
    {r : Quiver.Path b v} {s : Quiver.Path c₂ v}
    (h : pathGrid star p (q₁.comp q₂) = some ⟨v, r, s⟩) :
    ∃ (v₁ : V) (r₁ : Quiver.Path b v₁) (s₁ : Quiver.Path c₁ v₁) (r₂ : Quiver.Path v₁ v),
      pathGrid star p q₁ = some ⟨v₁, r₁, s₁⟩ ∧ pathGrid star s₁ q₂ = some ⟨v, r₂, s⟩ ∧
      r = r₁.comp r₂ := by
  rw [pathGrid_comp_right, Option.bind_eq_some_iff] at h; obtain ⟨⟨v₁, r₁, s₁⟩, h₁, h₂⟩ := h
  obtain ⟨⟨_, r₂, _⟩, h₃, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp h₂
  exact ⟨v₁, r₁, s₁, r₂, h₁, h₃, rfl⟩

private def GridCube [IsWeakRC star] {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) (r : Quiver.Path a d) : Prop :=
  ∀ {v_pq v_pr w : V} {pq : Quiver.Path b v_pq} {qp : Quiver.Path c v_pq}
    {pr : Quiver.Path b v_pr} {rp : Quiver.Path d v_pr} {pq_pr : Quiver.Path v_pq w}
    {pr_pq : Quiver.Path v_pr w}, pathGrid star p q = some ⟨v_pq, pq, qp⟩ →
  pathGrid star p r = some ⟨v_pr, pr, rp⟩ → pathGrid star pq pr = some ⟨w, pq_pr, pr_pq⟩ →
  ∃ (v_qr : V) (qr : Quiver.Path c v_qr) (rq : Quiver.Path d v_qr)
    (qp_qr : Quiver.Path v_pq w) (qr_qp : Quiver.Path v_qr w)
    (rp_rq : Quiver.Path v_pr w) (rq_rp : Quiver.Path v_qr w),
    pathGrid star q r = some ⟨v_qr, qr, rq⟩ ∧ pathGrid star qp qr = some ⟨w, qp_qr, qr_qp⟩ ∧
    pathGrid star rp rq = some ⟨w, rp_rq, rq_rp⟩ ∧
    qp_qr = pq_pr ∧ rp_rq = pr_pq ∧ qr_qp = rq_rp

private lemma pathGrid_cube_one [IsWeakRC star] {a b c d : V}
    (x : a ⟶ b) (y : a ⟶ c) (z : a ⟶ d) : GridCube star x.toPath y.toPath z.toPath := by
  intro _ _ w _ _ _ _ _ _ hxy hxz hlhs
  obtain ⟨xy', yx', h_xy, h_yx, rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hxy
  obtain ⟨xz', zx', h_xz, h_zx, rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hxz
  obtain ⟨l₁, l₂, h_l, h_l', rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hlhs
  obtain ⟨⟨v_yz, yz'⟩, yx₁, ⟨_, rhs0'⟩, h_yz, h_yx₁, h_r, heq1⟩ := IsWeakRC.rc_law h_xy h_xz h_l
  obtain ⟨⟨v_zy, zy'⟩, zx₁, ⟨_, rhs1'⟩, h_zy, h_zx₁, h_r2, heq2⟩ := IsWeakRC.rc_law h_xz h_xy h_l'
  cases h_yx₁.symm.trans h_yx; cases h_zx₁.symm.trans h_zx
  obtain rfl : v_yz = v_zy := IsWeakRC.target_eq h_yz h_zy
  obtain ⟨_, hw1, h_eq1⟩ := Quiver.Total.ext_iff.mp heq1; subst hw1
  obtain ⟨_, hw2, h_eq2⟩ := Quiver.Total.ext_iff.mp heq2; subst hw2
  have h_r0 : rhs0' = l₁ := (eq_of_heq h_eq1).symm
  have h_r1 : rhs1' = l₂ := (eq_of_heq h_eq2).symm
  obtain ⟨⟨_, r_sym'⟩, h_rsym, hw_s⟩ := IsWeakRC.exists_symm h_r; subst hw_s
  obtain ⟨⟨_, r_sym2'⟩, h_rsym2, hw_s2⟩ := IsWeakRC.exists_symm h_r2; subst hw_s2
  obtain ⟨zx₂, zy₂, ⟨_, rhs2'⟩, h_zx₂, h_zy₂, h_r3, heq3⟩ := IsWeakRC.rc_law h_yz h_yx h_rsym
  cases h_zx₂.symm.trans h_zx; cases h_zy₂.symm.trans h_zy; dsimp at h_r3 heq3
  obtain ⟨rfl, h_eq_r⟩ := Sigma.mk.inj (Option.some.inj (h_r3.symm.trans h_rsym2))
  have h_r2s : r_sym2' = r_sym' :=
    (eq_of_heq h_eq_r).symm.trans (eq_of_heq (Quiver.Total.ext_iff.mp heq3).2.2).symm
  rw [h_r2s] at h_rsym2
  exact ⟨v_yz, yz'.toPath, zy'.toPath, rhs0'.toPath, r_sym'.toPath, rhs1'.toPath, r_sym'.toPath,
    pathGrid_toPath_toPath_eq star h_yz h_zy, pathGrid_toPath_toPath_eq star h_r h_rsym,
    pathGrid_toPath_toPath_eq star h_r2 h_rsym2, by rw [h_r0], by rw [h_r1], rfl⟩

private lemma pathGrid_cube_one_one_path [IsWeakRC star] {a b c d : V}
    (x : a ⟶ b) (y : a ⟶ c) (r : Quiver.Path a d) : GridCube star x.toPath y.toPath r := by
  generalize hlen : r.length = n; induction n generalizing a b c d x y r with
  | zero => cases r with | cons => cases hlen | nil =>
    intro _ _ _ xy yx _ _ _ _ hxy hxr hlhs; rw [pathGrid_nil_right] at hxr; cases hxr
    rw [pathGrid_nil_right] at hlhs; cases hlhs
    exact ⟨c, .nil, y.toPath, .nil, yx, xy, yx, pathGrid_nil_right star y.toPath,
      pathGrid_nil_right star yx, hxy, rfl, rfl, rfl⟩
  | succ k ih =>
    intro _ _ _ _ _ _ _ _ pr_pq hxy hxr hlhs
    obtain ⟨_, z, r', hr'len, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ r hlen
    obtain ⟨_, _, _, _, hxz, hxr', rfl⟩ := pathGrid_comp_right_some star hxr
    obtain ⟨_, xy_xz, _, pq_pr₂, hl1, hl2, rfl⟩ := pathGrid_comp_right_some star hlhs
    obtain ⟨_, _, _, qp_qz, _, rp_qz, _, hyz, h_yxyz, h_zxz_y, h_qpqz, h_rpqz, h_qz⟩ :=
      pathGrid_cube_one star x y z hxy hxz hl1
    obtain ⟨_, z_x, _, _, rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hxz
    obtain ⟨yz_e, z_y, _, _, rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hyz
    rw [← h_rpqz] at hl2
    obtain ⟨v_yr, yr₂, ry₂, _, qr_qp₂, _, rq_rp₂, hyr₂, h_qz_yr, h_rx_ry, h_qp2, h_rp2, h_qr2⟩ :=
      ih z_x z_y r' hr'len h_zxz_y hxr' hl2
    exact ⟨v_yr, yz_e.toPath.comp yr₂, ry₂, xy_xz.comp pq_pr₂, qr_qp₂, pr_pq, rq_rp₂,
      by rw [pathGrid_comp_right, hyz]; simp [hyr₂],
      by rw [pathGrid_comp_right, h_yxyz]; simp [h_qz, h_qz_yr, h_qpqz, h_qp2],
      by rw [← h_rp2]; exact h_rx_ry, rfl, rfl, h_qr2⟩

private lemma pathGrid_cube_one_path_path [IsWeakRC star] {a b c d : V}
    (x : a ⟶ b) (q : Quiver.Path a c) (r : Quiver.Path a d) : GridCube star x.toPath q r := by
  generalize hlen : q.length = n; induction n generalizing a b c d x r q with
  | zero => cases q with | cons => cases hlen | nil =>
    intro _ _ _ _ _ xr rx _ _ hxq hxr hlhs; rw [pathGrid_nil_right] at hxq; cases hxq
    rw [pathGrid_nil_left] at hlhs; cases hlhs
    exact ⟨d, r, .nil, xr, rx, .nil, rx, pathGrid_nil_left star r, hxr,
      pathGrid_nil_right star rx, rfl, rfl, rfl⟩
  | succ k ih =>
    intro _ _ _ _ _ _ _ pq_pr _ hxq hxr hlhs
    obtain ⟨_, y, q', hq'len, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q hlen
    obtain ⟨_, _, _, _, hxy, hxq', rfl⟩ := pathGrid_comp_right_some star hxq
    obtain ⟨_, _, xr_xy, pr_pq₂, hl1, hl2, rfl⟩ := pathGrid_comp_left_some star hlhs
    obtain ⟨_, yr, ry, _, _, _, _, hyr, h_yxyr, h_rxry, h_yxyr_eq, h_rxry_eq, h_yrry⟩ :=
      pathGrid_cube_one_one_path star x y r hxy hxr hl1
    obtain ⟨_, y_x, _, _, rfl, rfl⟩ := pathGrid_toPath_toPath_inv star hxy
    rw [← h_yxyr_eq] at hl2
    obtain ⟨v_qr, qr, rq₂, _, qr_qx, _, rq₂_yr, hqr', h_qxqr, h_yr_rq₂, h_qp2, h_rp2, h_qr2⟩ :=
      ih y_x q' yr hq'len hxq' h_yxyr hl2
    exact ⟨v_qr, qr, ry.comp rq₂, pq_pr, qr_qx, xr_xy.comp pr_pq₂, rq₂_yr,
      by rw [pathGrid_comp_left, hyr]; simp [hqr'], by rw [← h_qp2]; exact h_qxqr,
      by rw [pathGrid_comp_right, h_rxry]; simp [← h_yrry, h_yr_rq₂, h_rxry_eq, h_rp2],
      rfl, rfl, h_qr2⟩

/-- General 3D cube law for `pathGrid`: stacking cubes along arbitrary paths `p`, `q`, `r`. -/
theorem pathGrid_cube [IsWeakRC star] {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) (r : Quiver.Path a d)
    {v_pq v_pr w : V} {pq : Quiver.Path b v_pq} {qp : Quiver.Path c v_pq}
    {pr : Quiver.Path b v_pr} {rp : Quiver.Path d v_pr} {pq_pr : Quiver.Path v_pq w}
    {pr_pq : Quiver.Path v_pr w} (hpq : pathGrid star p q = some ⟨v_pq, pq, qp⟩)
    (hpr : pathGrid star p r = some ⟨v_pr, pr, rp⟩)
    (hlhs : pathGrid star pq pr = some ⟨w, pq_pr, pr_pq⟩) :
    ∃ (v_qr : V) (qr : Quiver.Path c v_qr) (rq : Quiver.Path d v_qr)
      (qp_qr : Quiver.Path v_pq w) (qr_qp : Quiver.Path v_qr w)
      (rp_rq : Quiver.Path v_pr w) (rq_rp : Quiver.Path v_qr w),
      pathGrid star q r = some ⟨v_qr, qr, rq⟩ ∧ pathGrid star qp qr = some ⟨w, qp_qr, qr_qp⟩ ∧
      pathGrid star rp rq = some ⟨w, rp_rq, rq_rp⟩ ∧
      qp_qr = pq_pr ∧ rp_rq = pr_pq ∧ qr_qp = rq_rp := by
  suffices h : GridCube star p q r from h hpq hpr hlhs
  clear v_pq v_pr w pq qp pr rp pq_pr pr_pq hpq hpr hlhs
  generalize hlen : p.length = n; induction n generalizing a b c d q r p with
  | zero => cases p with | cons => cases hlen | nil =>
    intro _ _ w' _ _ _ _ pq_pr' pr_pq' hpq' hpr' hlhs'; rw [pathGrid_nil_left] at hpq' hpr'
    cases hpq'; cases hpr'
    exact ⟨w', pq_pr', pr_pq', pq_pr', .nil, pr_pq', .nil, hlhs',
      pathGrid_nil_left star pq_pr', pathGrid_nil_left star pr_pq', rfl, rfl, rfl⟩
  | succ k ih =>
    intro _ _ _ _ _ _ _ pq_pr' pr_pq' hpq' hpr' hlhs'
    obtain ⟨_, x, p', hp'len, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hlen
    obtain ⟨_, xq, _, _, hxq, hp'xq, rfl⟩ := pathGrid_comp_left_some star hpq'
    obtain ⟨_, xr, _, _, hxr, hp'xr, rfl⟩ := pathGrid_comp_left_some star hpr'
    obtain ⟨_, _, _, _, mid_qp', _, mid_rp', hxqr, h_qp'mid, h_rp'mid, h_qp_eq, h_rp_eq, h_mid⟩ :=
      ih p' xq xr hp'len hp'xq hp'xr hlhs'
    obtain ⟨v_qr, qr, rq, _, qr_qx, _, rq_rx, hqr, h_qxqr, h_rxrq, h_qx_eq, h_rx_eq, h_qr_eq⟩ :=
      pathGrid_cube_one_path_path star x q r hxq hxr hxqr
    exact ⟨v_qr, qr, rq, pq_pr', qr_qx.comp mid_qp', pr_pq', rq_rx.comp mid_rp', hqr,
      by rw [pathGrid_comp_left, h_qxqr, h_qx_eq]; simp [h_qp'mid, h_qp_eq],
      by rw [pathGrid_comp_left, h_rxrq, h_rx_eq]; simp [h_rp'mid, h_rp_eq],
      rfl, rfl, by rw [h_qr_eq, h_mid]⟩

/-- Right-cyclic cube law for `pathStar`. -/
theorem pathStar_rc_law [IsWeakRC star] {a b c d : V}
    {p : Quiver.Path a b} {q : Quiver.Path a c} {r : Quiver.Path a d}
    {pq pr : Quiver.PathStar b} {lhs : Quiver.PathStar pq.1}
    (hpq : pathStar star p q = some pq) (hpr : pathStar star p r = some pr)
    (hlhs : pathStar star pq.2 pr.2 = some lhs) :
    ∃ (qr qp : Quiver.PathStar c) (rhs : Quiver.PathStar qp.1),
      pathStar star q r = some qr ∧ pathStar star q p = some qp ∧
      pathStar star qp.2 qr.2 = some rhs ∧
      (Quiver.Total.mk (V := Paths V) ((Paths.of V).obj pq.1) ((Paths.of V).obj lhs.1) lhs.2 :
          Quiver.Total (Paths V)) =
        Quiver.Total.mk ((Paths.of V).obj qp.1) ((Paths.of V).obj rhs.1) rhs.2 := by
  simp only [pathStar, Option.map_eq_some_iff] at hpq hpr hlhs
  obtain ⟨⟨v_pq, _, qp₀⟩, hpq', rfl⟩ := hpq; obtain ⟨⟨_, _, _⟩, hpr', rfl⟩ := hpr
  obtain ⟨⟨w, pq_pr, _⟩, hlhs', rfl⟩ := hlhs
  obtain ⟨v_qr, qr₀, _, qp_qr, _, _, _, hqr, h_qpqr, _, h_eq, _, _⟩ :=
    pathGrid_cube star p q r hpq' hpr' hlhs'
  refine ⟨⟨v_qr, qr₀⟩, ⟨v_pq, qp₀⟩, ⟨w, qp_qr⟩, by simp [pathStar, hqr],
    by simp [pathStar, pathGrid_symm_some star hpq'], by simp [pathStar, h_qpqr], ?_⟩; rw [h_eq]

/-- `pathStar` packaged as a partial operation on the path category `Paths V`. -/
def pathsStar [IsWeakRC star] ⦃a b c : Paths V⦄ (p : a ⟶ b) (q : a ⟶ c) :
    Option (Quiver.Star b) := (pathStar star p q).map fun r ↦ ⟨(Paths.of V).obj r.1, r.2⟩

theorem pathsStar_def [IsWeakRC star] ⦃a b c : Paths V⦄ (p : a ⟶ b) (q : a ⟶ c) :
    pathsStar star p q = (pathStar star p q).map fun r ↦ ⟨(Paths.of V).obj r.1, r.2⟩ := rfl

@[simp, grind =] theorem pathsStar_apply [IsWeakRC star] ⦃a b c : Paths V⦄
    (p : a ⟶ b) (q : a ⟶ c) :
    pathsStar star p q = (pathStar star p q).map fun r ↦ ⟨(Paths.of V).obj r.1, r.2⟩ := rfl

/-- Extending a weak RC-system `star` on `V` to grids gives a weak RC-system `pathsStar star` on
`Paths V`. -/
instance pathsStar_isWeakRC [IsWeakRC star] : IsWeakRC (pathsStar star) where
  symm _ _ _ p q := by
    simp only [pathsStar_apply, Option.isSome_map]; exact pathStar_isSome_symm star p q
  target_eq _ _ _ _ _ _ _ hpq hqp := by
    obtain ⟨_, hpq₀, rfl⟩ := Option.map_eq_some_iff.mp hpq
    obtain ⟨_, hqp₀, rfl⟩ := Option.map_eq_some_iff.mp hqp
    exact pathStar_target_eq star hpq₀ hqp₀
  rc_law _ _ _ _ _ _ _ _ _ _ hpq hpr hlhs := by
    obtain ⟨_, hpq₀, rfl⟩ := Option.map_eq_some_iff.mp hpq
    obtain ⟨_, hpr₀, rfl⟩ := Option.map_eq_some_iff.mp hpr
    obtain ⟨_, hlhs₀, rfl⟩ := Option.map_eq_some_iff.mp hlhs
    obtain ⟨qr₀, qp₀, rhs₀, hqr₀, hqp₀, hrhs₀, heq⟩ := pathStar_rc_law star hpq₀ hpr₀ hlhs₀
    exact ⟨⟨(Paths.of V).obj qr₀.1, qr₀.2⟩, ⟨(Paths.of V).obj qp₀.1, qp₀.2⟩,
      ⟨(Paths.of V).obj rhs₀.1, rhs₀.2⟩,
      by rw [pathsStar_apply]; exact Option.map_eq_some_iff.mpr ⟨_, hqr₀, rfl⟩,
      by rw [pathsStar_apply]; exact Option.map_eq_some_iff.mpr ⟨_, hqp₀, rfl⟩,
      by rw [pathsStar_apply]; exact Option.map_eq_some_iff.mpr ⟨_, hrhs₀, rfl⟩, heq⟩

/-! #### Unit-Path Closure and Identity Absorption -/

/-- `QuiverPathAll P p` holds when every edge along `p : Quiver.Path a b` satisfies `P`. -/
def QuiverPathAll (P : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop) {a : V} : ∀ {b : V}, Quiver.Path a b → Prop
  | _, .nil => True | _, .cons p e => QuiverPathAll P p ∧ P e

@[simp] theorem quiverPathAll_nil (P : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop) (a : V) :
    QuiverPathAll P (.nil : Quiver.Path a a) := trivial

@[simp, grind =] theorem quiverPathAll_cons (P : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop) {a b c : V}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    QuiverPathAll P (p.cons e) ↔ QuiverPathAll P p ∧ P e := Iff.rfl

@[simp, grind =] theorem quiverPathAll_toPath (P : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop) {a b : V}
    (e : a ⟶ b) : QuiverPathAll P e.toPath ↔ P e := by simp [Quiver.Hom.toPath]

theorem quiverPathAll_comp (P : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    QuiverPathAll P (p.comp q) ↔ QuiverPathAll P p ∧ QuiverPathAll P q := by
  induction q with | nil => simp | cons _ _ ih => simp [ih, and_assoc]

theorem QuiverPathAll.mono {P Q : ∀ ⦃a b : V⦄, (a ⟶ b) → Prop}
    (h : ∀ ⦃a b : V⦄ {e : a ⟶ b}, P e → Q e) {a b : V} {p : Quiver.Path a b}
    (hp : QuiverPathAll P p) : QuiverPathAll Q p := by
  induction p with | nil => trivial | cons _ _ ih => exact ⟨ih hp.1, h hp.2⟩

/-- `IsUnitPath ε p` states that every edge of `p` belongs to the unit family `ε`. -/
def IsUnitPath (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) : Prop :=
  QuiverPathAll (IsUnitEdge ε) p

theorem isUnitPath_def (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) :
    IsUnitPath ε p ↔ QuiverPathAll (IsUnitEdge ε) p := Iff.rfl

@[simp, grind =] theorem isUnitPath_iff (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) :
    IsUnitPath ε p ↔ QuiverPathAll (IsUnitEdge ε) p := Iff.rfl

theorem IsUnitPath.source_eq_target {ε : ∀ a : V, a ⟶ a} {a b : V} {p : Quiver.Path a b}
    (hp : IsUnitPath ε p) : a = b := by
  rw [isUnitPath_iff] at hp; induction p with
  | nil => rfl | cons _ _ ih => exact (ih hp.1).trans hp.2.eq_endpoints

theorem pathStep_unit_left [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a c : V} (q : Quiver.Path a c) :
    pathStep star (ε a) q = some ⟨c, ε c, q⟩ := by
  induction q with | nil => rfl | cons _ f ih =>
    exact pathStep_cons_some star ih (hU.star_unit_left f) (hU.star_unit_right f)

theorem pathStep_unit_right [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b : V} (e : a ⟶ b) :
    pathStep star e (ε a).toPath = some ⟨b, e, (ε b).toPath⟩ :=
  pathStep_cons_some star (pathStep_nil star e) (hU.star_unit_right e) (hU.star_unit_left e)

private lemma pathGrid_unitPath_left_aux [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b c : V} (p : Quiver.Path a b) (hp : IsUnitPath ε p)
    (q : Quiver.Path a c) : ∃ (hab : a = b) (u : Quiver.Path c c),
      pathGrid star p q = some ⟨c, hab ▸ q, u⟩ ∧ IsUnitPath ε u ∧ u.length = p.length := by
  rw [isUnitPath_iff] at hp
  induction p with
  | nil => exact ⟨rfl, .nil, rfl, by simp, rfl⟩
  | cons p' e ih =>
    obtain ⟨hav, u', hgrid, hu', hlen⟩ := ih hp.1; have hvb := hp.2.eq_endpoints; subst hav hvb
    obtain rfl : e = ε a := (isUnitEdge_loop_iff ε e).mp hp.2
    refine ⟨rfl, u'.cons (ε c), ?_, ⟨hu', isUnitEdge_self ε c⟩, by simp [hlen]⟩
    dsimp [pathGrid] at hgrid ⊢; rw [hgrid, Option.bind_some, pathStep_unit_left star hU q]; rfl

theorem pathGrid_unitPath_left [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a c : V} {p : Quiver.Path a a} (hp : IsUnitPath ε p)
    (q : Quiver.Path a c) : ∃ u : Quiver.Path c c,
      pathGrid star p q = some ⟨c, q, u⟩ ∧ IsUnitPath ε u ∧ u.length = p.length :=
  let ⟨_, u, hgrid, hu, hlen⟩ := pathGrid_unitPath_left_aux star hU p hp q; ⟨u, hgrid, hu, hlen⟩

theorem pathGrid_unitPath_right [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b : V} (p : Quiver.Path a b) {q : Quiver.Path a a}
    (hq : IsUnitPath ε q) : ∃ u : Quiver.Path b b,
      pathGrid star p q = some ⟨b, u, p⟩ ∧ IsUnitPath ε u ∧ u.length = q.length :=
  let ⟨u, h, hu, hl⟩ := pathGrid_unitPath_left star hU hq p
  ⟨u, pathGrid_symm_some star h, hu, hl⟩

theorem pathGrid_unitPath_unitPath [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b c : V} {p : Quiver.Path a b} {q : Quiver.Path a c}
    (hp : IsUnitPath ε p) (hq : IsUnitPath ε q) : ∃ (r : Quiver.Path b c) (s : Quiver.Path c c),
      pathGrid star p q = some ⟨c, r, s⟩ ∧ IsUnitPath ε r ∧ IsUnitPath ε s := by
  obtain rfl : a = b := hp.source_eq_target; obtain rfl : a = c := hq.source_eq_target
  obtain ⟨u, hgrid, hu, _⟩ := pathGrid_unitPath_left star hU hp q; exact ⟨q, u, hgrid, hq, hu⟩

theorem pathStar_unitPath_left [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a c : V} {p : Quiver.Path a a} (hp : IsUnitPath ε p)
    (q : Quiver.Path a c) : pathStar star p q = some ⟨c, q⟩ := by
  obtain ⟨_, hgrid, _, _⟩ := pathGrid_unitPath_left star hU hp q; simp [pathStar, hgrid]

theorem pathStar_unitPath_left_gen [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b c : V} {p : Quiver.Path a b} (hp : IsUnitPath ε p)
    (q : Quiver.Path a c) : ∃ h : a = b, pathStar star p q = some ⟨c, h ▸ q⟩ := by
  obtain rfl : a = b := hp.source_eq_target; exact ⟨rfl, pathStar_unitPath_left star hU hp q⟩

theorem pathStar_unitPath_right [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b : V} (p : Quiver.Path a b) {q : Quiver.Path a a}
    (hq : IsUnitPath ε q) : ∃ u : Quiver.Path b b,
      pathStar star p q = some ⟨b, u⟩ ∧ IsUnitPath ε u ∧ u.length = q.length :=
  let ⟨u, h, hu, hl⟩ := pathGrid_unitPath_right star hU p hq; ⟨u, by simp [pathStar, h], hu, hl⟩

theorem pathStar_unitPath_right_gen [IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : IsUnitFamily star ε) {a b c : V} (p : Quiver.Path a b) {q : Quiver.Path a c}
    (hq : IsUnitPath ε q) : ∃ u : Quiver.Path b b,
      pathStar star p q = some ⟨b, u⟩ ∧ IsUnitPath ε u ∧ u.length = q.length := by
  obtain rfl : a = c := hq.source_eq_target; exact pathStar_unitPath_right star hU p hq

end PathGrid

/-! ### Section 5: Positive and Negative Witnesses -/

section Witnesses

/-- Affine-reflection `xor` right-cyclic operation on `Codiscrete Bool`. -/
def codiscreteBoolXorStar ⦃a b c : Codiscrete Bool⦄ (_ : a ⟶ b) (_ : a ⟶ c) :
    Option (Quiver.Star b) := some ⟨Codiscrete.mk (xor a.as (xor b.as c.as)), ()⟩

/-- Dual `xor` left-cyclic operation on `Codiscrete Bool`. -/
def codiscreteBoolXorLStar ⦃a b c : Codiscrete Bool⦄ (_ : a ⟶ c) (_ : b ⟶ c) :
    Option (Quiver.Costar b) := some ⟨Codiscrete.mk (xor a.as (xor b.as c.as)), ()⟩

/-- Positive witness: `codiscreteBoolXorStar` on `Codiscrete Bool` is a left-non-degenerate weak
RC-system admitting no unit family, and its `UnitCompletion` is a unital weak RC-system. -/
theorem witness_codiscreteBoolXorStar :
    IsWeakRC codiscreteBoolXorStar ∧ IsLeftNondegenerateWeakRC codiscreteBoolXorStar ∧
      (¬ ∃ ε, IsUnitFamily codiscreteBoolXorStar ε) ∧
      IsUnitalWeakRC (UnitCompletion.star codiscreteBoolXorStar)
        (UnitCompletion.unit (V := Codiscrete Bool)) := by
  have hW : IsWeakRC codiscreteBoolXorStar :=
    ⟨fun _ _ _ _ _ ↦ Iff.rfl, fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ _ _ _ _ hxy hyx ↦ by
      cases Option.some.inj hxy; cases Option.some.inj hyx
      cases va <;> cases vb <;> cases vc <;> rfl,
    fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ ⟨vd⟩ _ _ _ _ _ _ hxy hxz hlhs ↦ by
      cases Option.some.inj hxy; cases Option.some.inj hxz; cases Option.some.inj hlhs
      cases va <;> cases vb <;> cases vc <;> cases vd <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  have hL : IsLeftNondegenerateWeakRC codiscreteBoolXorStar :=
    ⟨fun ⟨va⟩ ⟨vb⟩ _ ↦ ⟨fun y ↦ ⟨Codiscrete.mk (xor va (xor vb y.1.as)), ()⟩,
      ⟨fun ⟨⟨y₁⟩, ⟨⟩⟩ ⟨⟨y₂⟩, ⟨⟩⟩ h ↦ by
        have h' := congrArg (fun p : Quiver.Star (Codiscrete.mk vb) ↦ p.1.as) h
        cases va <;> cases vb <;> cases y₁ <;> cases y₂ <;> simp_all,
      fun ⟨⟨z⟩, ⟨⟩⟩ ↦ ⟨⟨Codiscrete.mk (xor va (xor vb z)), ()⟩,
        by cases va <;> cases vb <;> cases z <;> rfl⟩⟩, fun _ ↦ rfl⟩⟩
  refine ⟨hW, hL,
    fun ⟨ε, hε⟩ ↦ Bool.false_ne_true (congrArg (fun p : Quiver.Star (Codiscrete.mk true) ↦ p.1.as)
      (Option.some.inj (hε.star_self (a := Codiscrete.mk false) (b := Codiscrete.mk true) ()))),
    @UnitCompletion.isUnitalWeakRC_of_leftNondegenerate _ _ codiscreteBoolXorStar hW hL⟩

/-- `codiscreteBoolXorStar` and `codiscreteBoolXorLStar` form a left-non-degenerate weak
RLC-system on `Codiscrete Bool`. -/
theorem witness_codiscreteBoolXorRLC :
    IsWeakRLC codiscreteBoolXorStar codiscreteBoolXorLStar ∧
      IsLeftNondegenerateWeakCoRC (lstarToBullet codiscreteBoolXorLStar) :=
  ⟨⟨witness_codiscreteBoolXorStar.1,
    ⟨⟨fun _ _ _ _ _ ↦ Iff.rfl, fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ _ _ _ _ hxy hyx ↦ by
      cases Option.some.inj hxy; cases Option.some.inj hyx
      cases va <;> cases vb <;> cases vc <;> rfl,
    fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ ⟨vd⟩ _ _ _ _ _ _ hxy hxz hlhs ↦ by
      cases Option.some.inj hxy; cases Option.some.inj hxz; cases Option.some.inj hlhs
      cases va <;> cases vb <;> cases vc <;> cases vd <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩⟩,
    fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ _ _ _ _ _ hxy _ ↦ by
      obtain ⟨rfl, _⟩ := Option.some.inj hxy; cases va <;> cases vb <;> cases vc <;> rfl,
    fun ⟨va⟩ ⟨vb⟩ ⟨vc⟩ _ _ _ _ _ hxy _ ↦ by
      obtain ⟨rfl, _⟩ := Option.some.inj hxy; cases va <;> cases vb <;> cases vc <;> rfl⟩,
    ⟨fun ⟨va⟩ ⟨vc⟩ _ ↦ ⟨fun y ↦ ⟨Codiscrete.mk (xor y.1.as (xor va vc)), ()⟩,
      ⟨fun ⟨⟨y₁⟩, ⟨⟩⟩ ⟨⟨y₂⟩, ⟨⟩⟩ h ↦ by
        have h' := congrArg (fun p : Quiver.Costar (Codiscrete.mk va) ↦ p.1.as) h
        cases va <;> cases vc <;> cases y₁ <;> cases y₂ <;> simp_all,
      fun ⟨⟨z⟩, ⟨⟩⟩ ↦ ⟨⟨Codiscrete.mk (xor z (xor va vc)), ()⟩,
        by cases va <;> cases vc <;> cases z <;> rfl⟩⟩, fun _ ↦ rfl⟩⟩⟩

/-- Non-left-injective total weak RC-system on `SingleObj (ZMod 3)`: `star 1 2 = 1` and all
other pairs return `0`. -/
def zmod3NonInjStar :
    ∀ ⦃a b c : SingleObj (ZMod 3)⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b) :=
  fun ⦃_ b _⦄ x y ↦ let xv : ZMod 3 := x; let yv : ZMod 3 := y
    if xv = 1 ∧ yv = 2 then some ⟨b, (1 : ZMod 3)⟩ else some ⟨b, (0 : ZMod 3)⟩

/-- Negative witness: without left-injectivity, `zmod3NonInjStar` is a weak RC-system whose
`UnitCompletion` fails the RC-law. -/
theorem witness_zmod3NonInjStar_completion_fails :
    IsWeakRC zmod3NonInjStar ∧ ¬ IsLeftInjectiveWeakRC zmod3NonInjStar ∧
      ¬ IsWeakRC (UnitCompletion.star zmod3NonInjStar) := by
  let s₀ := SingleObj.star (ZMod 3); let h : ZMod 3 → (s₀ ⟶ s₀) := id
  let val {a b : SingleObj (ZMod 3)} (f : a ⟶ b) : ZMod 3 := f
  have hne2 : ∀ {u v w : SingleObj (ZMod 3)} {p : u ⟶ v} {q : u ⟶ w} {r : Quiver.Star v},
      zmod3NonInjStar p q = some r → val r.2 ≠ 2 := fun hr ↦ by
    dsimp [val, zmod3NonInjStar] at hr
    split_ifs at hr <;> obtain rfl := Option.some.inj hr <;> · dsimp; decide
  have hz : ∀ {u v : ZMod 3}, ¬(u = 1 ∧ v = 2) → zmod3NonInjStar (h u) (h v) = some ⟨s₀, h 0⟩ :=
    fun huv ↦ by dsimp [zmod3NonInjStar, h]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc huv]
  have hsome : ∀ {u v w : SingleObj (ZMod 3)} (p : u ⟶ v) (q : u ⟶ w),
      ∃ r, zmod3NonInjStar p q = some r :=
    fun p q ↦ by dsimp [zmod3NonInjStar]; split_ifs <;> exact ⟨_, rfl⟩
  refine ⟨⟨fun _ _ _ x y ↦ by dsimp [zmod3NonInjStar]; split_ifs <;> rfl,
     fun _ _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _,
     fun a b c d x y z xy xz lhs _ hxz hlhs ↦ by
      obtain rfl : a = s₀ := Subsingleton.elim _ _; obtain rfl : b = s₀ := Subsingleton.elim _ _
      obtain rfl : c = s₀ := Subsingleton.elim _ _; obtain rfl : d = s₀ := Subsingleton.elim _ _
      have hl0 : val lhs.2 = 0 := by
        dsimp [val, zmod3NonInjStar] at hlhs
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 (hne2 hxz)] at hlhs
        exact (congrArg val (Sigma.mk.inj (Option.some.inj hlhs)).2.eq).symm
      obtain ⟨yz, hyz⟩ := hsome y z; obtain ⟨yx, hyx⟩ := hsome y x
      exact ⟨yz, yx, ⟨s₀, h 0⟩, hyz, hyx, hz fun hc ↦ hne2 hyz hc.2, Quiver.Total.ext
        ((Subsingleton.elim xy.1 s₀).trans (Subsingleton.elim yx.1 s₀).symm)
        (Subsingleton.elim lhs.1 s₀) (heq_of_eq hl0)⟩⟩,
    fun hI ↦ absurd
      (show (1 : ZMod 3) = 2 from hI.eq_of_star_eq (h 0) (hz (by decide)) (hz (by decide)))
      (by decide), fun hR ↦ ?_⟩
  let s := UnitCompletion.of s₀; let z0 : s ⟶ s := .orig (h 0)
  have hne : ∀ {u v : ZMod 3}, u ≠ v → (⟨s₀, h u⟩ : Quiver.Star s₀) ≠ ⟨s₀, h v⟩ :=
    fun huv heq ↦ huv (eq_of_heq (Sigma.mk.inj heq).2)
  have hzo : ∀ (u v : ZMod 3), u ≠ v → ¬(u = 1 ∧ v = 2) →
      UnitCompletion.star zmod3NonInjStar (.orig (h u) : s ⟶ s) (.orig (h v)) = some ⟨s, z0⟩ :=
    fun _ _ huv h12 ↦ by rw [UnitCompletion.star_orig_of_ne _ (hne huv), hz h12]; rfl
  have h12 : UnitCompletion.star zmod3NonInjStar (.orig (h 1) : s ⟶ s) (.orig (h 2)) =
      some ⟨s, .orig (h 1)⟩ := by rw [UnitCompletion.star_orig_of_ne _ (hne (by decide))]; rfl
  obtain ⟨_, _, h3⟩ := Quiver.Total.ext_iff.mp (hR.rc_law_eq (hzo 0 1 (by decide) (by decide))
    (hzo 0 2 (by decide) (by decide)) (UnitCompletion.star_orig_self _ (h 0))
    h12 (hzo 1 0 (by decide) (by decide)) (hzo 0 1 (by decide) (by decide)))
  exact UnitCompletion.unit_ne_orig rfl (h 0) (eq_of_heq h3)

end Witnesses

end CategoryTheory.Garside
