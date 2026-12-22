module

public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor

/-!
# Toric Support Functions and the Toric Picard Group

For a finite fan `Φ` of toric cones in an integral lattice `i : N →+ V`, torus-invariant Cartier
divisors are modeled by integral cone-linear support functions `SupportFunction Φ` on `Φ.support`:
real-valued functions agreeing on each cone `σ ∈ Φ.cones` with the real extension of some integral
character `m : N →+ ℤ`. Evaluating `-ψ` at the primitive ray generators `i (Φ.rayGenerator ρ)`
defines an injective group homomorphism `Φ.divisorOfSupportFunction` into `Φ.Ray →₀ ℤ` sending
global character functions `Φ.ofCharacter m` onto `Φ.principalDivisorHom m`, and therefore embeds
the toric Picard group `Φ.ToricPicardGroup` into `Φ.ToricClassGroup`.

We establish functorial pullback `SupportFunction.comap`, the cone-by-cone Cartier membership
criterion, triviality of `ToricPicardGroup` on affine fans, the Cartier and Picard isomorphisms
`supportFunctionEquivDivisor` and `toricPicardEquivClassGroup` on regular fans, and the simplicial
finite-index property asserting that every torus-invariant Weil divisor (and every class in
`ToricClassGroup`) has a positive natural multiple in the Cartier / Picard image.

## Main declarations

- `TauCeti.Toric.Fan.SupportFunction`, `TauCeti.Toric.Fan.ofCharacter`,
  `TauCeti.Toric.Fan.ofCharacterHom`, `TauCeti.Toric.Fan.SupportFunction.comap`: integral
  cone-linear support functions, global character support functions, and functorial pullback along
  fan morphisms.
- `TauCeti.Toric.Fan.divisorOfSupportFunction`, `TauCeti.Toric.Fan.ToricPicardGroup`,
  `TauCeti.Toric.Fan.toToricPicardGroup`, `TauCeti.Toric.Fan.picardToClassGroupHom`: injective
  Cartier-to-Weil homomorphism, toric Picard group, and injective Picard-to-class-group map.
- `TauCeti.Toric.Fan.supportFunctionEquivDivisor`, `TauCeti.Toric.Fan.toricPicardEquivClassGroup`,
  `TauCeti.Toric.Fan.exists_pos_nsmul_mem_range_divisorOfSupportFunction`,
  `TauCeti.Toric.Fan.exists_pos_nsmul_mem_range_picardToClassGroupHom`: Cartier/Picard isomorphisms
  for regular fans and positive Cartier multiples on simplicial fans.
-/

public section

namespace TauCeti.Toric.Fan

section SupportFunctionGroup

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- An *integral support function* (torus-invariant Cartier divisor) on a finite fan `Φ` is a
function `Φ.support → ℝ` that restricts on every cone `σ ∈ Φ.cones` to the real extension of an
integral character `m : N →+ ℤ`. -/
structure SupportFunction (Φ : Fan i) where
  /-- Pointwise real values on the support `|Φ|` of the fan. -/
  toFun : Φ.support → ℝ
  /-- On every cone of `Φ`, `toFun` agrees with the real extension of some character in `N →+ ℤ`. -/
  exists_character : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
    ∀ (x : V) (hx : x ∈ σ), toFun ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x

/-- Support of a fan is closed under nonnegative real scaling. -/
theorem smul_mem_support (Φ : Fan i) {c : ℝ} (hc : 0 ≤ c) {x : V} (hx : x ∈ Φ.support) :
    c • x ∈ Φ.support :=
  let ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
  Φ.subset_support hσ (σ.smul_mem hc hxσ)

namespace SupportFunction

variable {Φ : Fan i}

/-- `SupportFunction Φ` coerces to functions `Φ.support → ℝ`. -/
instance instFunLike : FunLike (SupportFunction Φ) Φ.support ℝ where
  coe := toFun
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; congr

/-- The underlying field `ψ.toFun` agrees with the function coercion `⇑ψ`. -/
@[simp] theorem toFun_eq_coe (ψ : SupportFunction Φ) : ψ.toFun = ⇑ψ := (rfl)

/-- Function coercion of a `SupportFunction` constructor equals its underlying function. -/
@[simp]
theorem coe_mk (f : Φ.support → ℝ)
    (hf : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
      ∀ (x : V) (hx : x ∈ σ), f ⟨x, Φ.subset_support hσ hx⟩ = Φ.lattice.realCharacter m x) :
    ⇑(⟨f, hf⟩ : SupportFunction Φ) = f := (rfl)

/-- Extensionality for integral support functions: equality is determined pointwise on
`Φ.support`. -/
@[ext]
theorem ext {ψ₁ ψ₂ : SupportFunction Φ} (h : ∀ x : Φ.support, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

/-- Pointwise zero support function. -/
instance instZero : Zero (SupportFunction Φ) where
  zero := ⟨0, fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

/-- Pointwise sum of two support functions. -/
instance instAdd : Add (SupportFunction Φ) where
  add ψ₁ ψ₂ := ⟨ψ₁ + ψ₂, fun σ hσ ↦ by
    obtain ⟨m₁, hm₁⟩ := ψ₁.exists_character σ hσ
    obtain ⟨m₂, hm₂⟩ := ψ₂.exists_character σ hσ
    exact ⟨m₁ + m₂, fun x hx ↦ by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, ← hm₁ x hx, ← hm₂ x hx,
        toFun_eq_coe]⟩⟩

/-- Pointwise negation of a support function. -/
instance instNeg : Neg (SupportFunction Φ) where
  neg ψ := ⟨-ψ, fun σ hσ ↦ by
    obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
    exact ⟨-m, fun x hx ↦ by
      simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, ← hm x hx, toFun_eq_coe]⟩⟩

/-- Pointwise difference of two support functions. -/
instance instSub : Sub (SupportFunction Φ) where
  sub ψ₁ ψ₂ := ⟨ψ₁ - ψ₂, fun σ hσ ↦ by
    obtain ⟨m₁, hm₁⟩ := ψ₁.exists_character σ hσ
    obtain ⟨m₂, hm₂⟩ := ψ₂.exists_character σ hσ
    exact ⟨m₁ - m₂, fun x hx ↦ by
      simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, ← hm₁ x hx, ← hm₂ x hx,
        toFun_eq_coe]⟩⟩

/-- Natural-number scalar multiplication on support functions. -/
instance instSMulNat : SMul ℕ (SupportFunction Φ) where
  smul n ψ := ⟨n • ⇑ψ, fun σ hσ ↦ by
    obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
    exact ⟨n • m, fun x hx ↦ by
      simp only [Pi.smul_apply, map_nsmul, LinearMap.smul_apply, ← hm x hx, toFun_eq_coe]⟩⟩

/-- Integer scalar multiplication on support functions. -/
instance instSMulInt : SMul ℤ (SupportFunction Φ) where
  smul z ψ := ⟨z • ⇑ψ, fun σ hσ ↦ by
    obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
    exact ⟨z • m, fun x hx ↦ by
      simp only [Pi.smul_apply, map_zsmul, LinearMap.smul_apply, ← hm x hx, toFun_eq_coe]⟩⟩

/-- `SupportFunction Φ` forms an additive commutative group under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (SupportFunction Φ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul n ψ := n • ψ
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ n ψ := ext fun x ↦ succ_nsmul (ψ x) n
  zsmul z ψ := z • ψ
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n ψ := ext fun x ↦ SubNegMonoid.zsmul_succ' n (ψ x)
  zsmul_neg' n ψ := ext fun x ↦ SubNegMonoid.zsmul_neg' n (ψ x)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Evaluation of the zero support function at a point of `Φ.support`. -/
@[simp, grind =] theorem zero_apply (x : Φ.support) : (0 : SupportFunction Φ) x = 0 := (rfl)

/-- Evaluation of a sum of support functions at a point of `Φ.support`. -/
@[simp, grind =]
theorem add_apply (ψ₁ ψ₂ : SupportFunction Φ) (x : Φ.support) : (ψ₁ + ψ₂) x = ψ₁ x + ψ₂ x := (rfl)

/-- Evaluation of the negation of a support function at a point of `Φ.support`. -/
@[simp, grind =] theorem neg_apply (ψ : SupportFunction Φ) (x : Φ.support) : (-ψ) x = -ψ x := (rfl)

/-- Evaluation of a difference of support functions at a point of `Φ.support`. -/
@[simp, grind =]
theorem sub_apply (ψ₁ ψ₂ : SupportFunction Φ) (x : Φ.support) : (ψ₁ - ψ₂) x = ψ₁ x - ψ₂ x := (rfl)

/-- Evaluation of a natural multiple of a support function at a point of `Φ.support`. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (ψ : SupportFunction Φ) (x : Φ.support) : (n • ψ) x = n • ψ x := (rfl)

/-- Evaluation of an integer multiple of a support function at a point of `Φ.support`. -/
@[simp, grind =]
theorem zsmul_apply (z : ℤ) (ψ : SupportFunction Φ) (x : Φ.support) : (z • ψ) x = z • ψ x := (rfl)

/-- Every integral support function vanishes at the origin when the fan is nonempty. -/
@[simp]
theorem map_zero (ψ : SupportFunction Φ) (h0 : (0 : V) ∈ Φ.support) : ψ ⟨0, h0⟩ = 0 := by
  obtain ⟨σ, hσ, -⟩ := Φ.mem_support.1 h0
  obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  simpa using hm 0 (zero_mem σ)

/-- Every integral support function is positively homogeneous on `Φ.support`. -/
@[simp]
theorem map_nonneg_smul (ψ : SupportFunction Φ) {c : ℝ} (hc : 0 ≤ c) (x : Φ.support) :
    ψ ⟨c • x.val, Φ.smul_mem_support hc x.property⟩ = c * ψ x := by
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 x.property
  obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  have hcx : ψ ⟨c • x.val, Φ.smul_mem_support hc x.property⟩ =
      Φ.lattice.realCharacter m (c • x.val) :=
    hm (c • x.val) (σ.smul_mem hc hxσ)
  have hx' : ψ x = Φ.lattice.realCharacter m x.val := hm x.val hxσ
  rw [hcx, hx', map_smul, smul_eq_mul]

section Comap

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'}
  {Ψ : Fan i'}

/-- Contravariant pullback of integral support functions along a morphism of fans `Ψ → Φ`. -/
noncomputable def comap (f : FanHom Ψ Φ) : SupportFunction Φ →+ SupportFunction Ψ where
  toFun ψ :=
    { toFun := fun x ↦ ψ ⟨f.realMap x.val, f.mapsTo_support x.property⟩
      exists_character := fun σ hσ ↦ by
        obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
        obtain ⟨m, hm⟩ := ψ.exists_character τ hτ
        refine ⟨m.comp f.latticeMap, fun x hx ↦ ?_⟩
        rw [Ψ.lattice.realCharacter_comp Φ.lattice f.latticeMap f.realMap f.map_lattice m]
        exact hm (f.realMap x) (hστ ⟨x, hx, rfl⟩) }
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl

/-- Evaluation of the pulled-back support function `comap f ψ` at a point of `Ψ.support`. -/
@[simp, grind =]
theorem comap_apply (f : FanHom Ψ Φ) (ψ : SupportFunction Φ) (x : Ψ.support) :
    comap f ψ x = ψ ⟨f.realMap x.val, f.mapsTo_support x.property⟩ := (rfl)

/-- Pulling back along the identity fan morphism is the identity homomorphism. -/
@[simp]
theorem comap_id : comap (FanHom.id Φ) = AddMonoidHom.id (SupportFunction Φ) := by ext ψ x; simp

/-- Contravariant functoriality of `SupportFunction.comap` under fan morphism composition. -/
@[simp]
theorem comap_comp {N'' V'' : Type*} [AddCommGroup N''] [AddCommGroup V''] [Module ℝ V'']
    {i'' : N'' →+ V''} {Ω : Fan i''} (g : FanHom Ψ Φ) (f : FanHom Ω Ψ) :
    comap (g.comp f) = (comap f).comp (comap g) := by ext ψ x; simp

end Comap

end SupportFunction

/-- The global linear support function `x ↦ -m_ℝ(x)` associated with a character `m : N →+ ℤ`. -/
noncomputable def ofCharacter (Φ : Fan i) (m : N →+ ℤ) : SupportFunction Φ where
  toFun x := -Φ.lattice.realCharacter m x.val
  exists_character _ _ := ⟨-m, fun _ _ ↦ by simp⟩

/-- Definitional unfolding of the function coercion of `Φ.ofCharacter m`. -/
theorem ofCharacter_def (Φ : Fan i) (m : N →+ ℤ) :
    ⇑(Φ.ofCharacter m) = fun x : Φ.support ↦ -Φ.lattice.realCharacter m x.val := (rfl)

/-- Evaluation of `Φ.ofCharacter m` at a point of `Φ.support`. -/
@[simp, grind =]
theorem ofCharacter_apply (Φ : Fan i) (m : N →+ ℤ) (x : Φ.support) :
    Φ.ofCharacter m x = -Φ.lattice.realCharacter m x.val := (rfl)

/-- Bundled additive homomorphism sending `m : N →+ ℤ` to `Φ.ofCharacter m`. -/
noncomputable def ofCharacterHom (Φ : Fan i) : (N →+ ℤ) →+ SupportFunction Φ where
  toFun := Φ.ofCharacter
  map_zero' := SupportFunction.ext fun _ ↦ by simp
  map_add' _ _ := SupportFunction.ext fun _ ↦ by simp; ring

/-- Evaluation of `Φ.ofCharacterHom` on a character `m : N →+ ℤ`. -/
@[simp, grind =]
theorem ofCharacterHom_apply (Φ : Fan i) (m : N →+ ℤ) :
    Φ.ofCharacterHom m = Φ.ofCharacter m := (rfl)

/-- Pulling back a global character support function along `f : FanHom Ψ Φ` composes the character
with `f.latticeMap`. -/
@[simp]
theorem SupportFunction.comap_ofCharacter {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} {Ψ : Fan i'} {Φ : Fan i} (f : FanHom Ψ Φ) (m : N →+ ℤ) :
    SupportFunction.comap f (Φ.ofCharacter m) = Ψ.ofCharacter (m.comp f.latticeMap) := by
  ext x; simp [Ψ.lattice.realCharacter_comp Φ.lattice f.latticeMap f.realMap f.map_lattice m]

end SupportFunctionGroup

section CartierDivisors

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma existsUnique_int_neg_apply_rayGenerator (Φ : Fan i) (ψ : SupportFunction Φ)
    (ρ : Φ.Ray) :
    ∃! k : ℤ, (k : ℝ) = -ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ := by
  obtain ⟨m, hm⟩ := ψ.exists_character ρ.toCone.val ρ.toCone.property
  have hval : ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ =
      (m (Φ.rayGenerator ρ) : ℝ) := by
    rw [← Φ.lattice.realCharacter_apply]; exact hm (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem ρ)
  refine ⟨-m (Φ.rayGenerator ρ), by simp [hval], fun k hk ↦ Int.cast_injective (α := ℝ) ?_⟩
  rw [hk, hval, Int.cast_neg]

/-- The invariant Cartier-to-Weil divisor homomorphism sending `ψ` to `∑_ρ (-ψ(i(u_ρ))) D_ρ`. -/
noncomputable def divisorOfSupportFunction (Φ : Fan i) : SupportFunction Φ →+ (Φ.Ray →₀ ℤ) where
  toFun ψ := Finsupp.equivFunOnFinite.symm
    (fun ρ ↦ (existsUnique_int_neg_apply_rayGenerator Φ ψ ρ).choose)
  map_zero' := by
    ext ρ; apply Int.cast_injective (α := ℝ)
    have h := (existsUnique_int_neg_apply_rayGenerator Φ 0 ρ).choose_spec.1
    have happ : (Finsupp.equivFunOnFinite.symm
        (fun ν ↦ (existsUnique_int_neg_apply_rayGenerator Φ 0 ν).choose)) ρ =
        (existsUnique_int_neg_apply_rayGenerator Φ 0 ρ).choose := by simp
    rw [happ, h]; simp
  map_add' ψ₁ ψ₂ := by
    ext ρ; apply Int.cast_injective (α := ℝ)
    have h₁₂ := (existsUnique_int_neg_apply_rayGenerator Φ (ψ₁ + ψ₂) ρ).choose_spec.1
    have h₁ := (existsUnique_int_neg_apply_rayGenerator Φ ψ₁ ρ).choose_spec.1
    have h₂ := (existsUnique_int_neg_apply_rayGenerator Φ ψ₂ ρ).choose_spec.1
    simp only [FunLike.coe_add, Pi.add_apply, Int.cast_add]
    have ha : (Finsupp.equivFunOnFinite.symm
        (fun ν ↦ (existsUnique_int_neg_apply_rayGenerator Φ (ψ₁ + ψ₂) ν).choose)) ρ =
        (existsUnique_int_neg_apply_rayGenerator Φ (ψ₁ + ψ₂) ρ).choose := by simp
    have hb : (Finsupp.equivFunOnFinite.symm
        (fun ν ↦ (existsUnique_int_neg_apply_rayGenerator Φ ψ₁ ν).choose)) ρ =
        (existsUnique_int_neg_apply_rayGenerator Φ ψ₁ ρ).choose := by simp
    have hc : (Finsupp.equivFunOnFinite.symm
        (fun ν ↦ (existsUnique_int_neg_apply_rayGenerator Φ ψ₂ ν).choose)) ρ =
        (existsUnique_int_neg_apply_rayGenerator Φ ψ₂ ρ).choose := by simp
    rw [ha, hb, hc, h₁₂, h₁, h₂, SupportFunction.add_apply, neg_add]

/-- Real cast of `(Φ.divisorOfSupportFunction ψ) ρ` equals `-ψ(i(u_ρ))`. -/
@[simp, grind =]
theorem cast_divisorOfSupportFunction_apply (Φ : Fan i) (ψ : SupportFunction Φ) (ρ : Φ.Ray) :
    ((Φ.divisorOfSupportFunction ψ ρ : ℤ) : ℝ) =
      -ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ := by
  have happ : Φ.divisorOfSupportFunction ψ ρ =
      (existsUnique_int_neg_apply_rayGenerator Φ ψ ρ).choose := by simp [divisorOfSupportFunction]
  rw [happ]; exact (existsUnique_int_neg_apply_rayGenerator Φ ψ ρ).choose_spec.1

/-- On any ray `ρ` of a cone `σ` where `ψ` agrees with `m_ℝ`, `(D_ψ)(ρ) = -m(u_ρ)`. -/
theorem divisorOfSupportFunction_apply_of_eq_realCharacter {Φ : Fan i} {ψ : SupportFunction Φ}
    {σ : Φ.cones} {m : N →+ ℤ}
    (hm : ∀ (x : V) (hx : x ∈ σ.val), ψ ⟨x, Φ.subset_support σ.property hx⟩ =
        Φ.lattice.realCharacter m x)
    {ρ : Φ.Ray} (hρ : ρ.toCone ≤ σ) :
    Φ.divisorOfSupportFunction ψ ρ = -m (Φ.rayGenerator ρ) := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_divisorOfSupportFunction_apply, Int.cast_neg, ← Φ.lattice.realCharacter_apply]
  exact congrArg Neg.neg (hm (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hρ))

/-- `Φ.divisorOfSupportFunction` is injective: an integral support function is determined by its
values on the primitive ray generators. -/
theorem divisorOfSupportFunction_injective (Φ : Fan i) :
    Function.Injective Φ.divisorOfSupportFunction := by
  rw [injective_iff_map_eq_zero]; intro ψ hψ; ext ⟨x, hx⟩
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
  obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
  have hx_hull : x ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  have hker : ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) ⊆
      LinearMap.ker (Φ.lattice.realCharacter m) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    have h0 : ((Φ.divisorOfSupportFunction ψ ρ : ℤ) : ℝ) = 0 := by simp [hψ]
    rw [cast_divisorOfSupportFunction_apply, neg_eq_zero] at h0
    exact (hm (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hρ)).symm.trans h0
  exact (hm x hxσ).trans (Submodule.span_le.2 hker (PointedCone.hull_le_span ℝ _ hx_hull))

/-- Two support functions are equal iff their associated Weil divisors are equal. -/
theorem supportFunction_eq_iff_divisorOfSupportFunction_eq {Φ : Fan i}
    {ψ₁ ψ₂ : SupportFunction Φ} :
    ψ₁ = ψ₂ ↔ Φ.divisorOfSupportFunction ψ₁ = Φ.divisorOfSupportFunction ψ₂ :=
  ⟨congrArg _, fun h ↦ Φ.divisorOfSupportFunction_injective h⟩

/-- Two support functions are equal iff they agree on all primitive ray generators. -/
theorem supportFunction_eq_iff_forall_rayGenerator {Φ : Fan i} {ψ₁ ψ₂ : SupportFunction Φ} :
    ψ₁ = ψ₂ ↔ ∀ ρ : Φ.Ray,
      ψ₁ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ =
        ψ₂ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ := by
  rw [supportFunction_eq_iff_divisorOfSupportFunction_eq, DFunLike.ext_iff]
  refine ⟨fun h ρ ↦ ?_, fun h ρ ↦ Int.cast_injective (α := ℝ) ?_⟩
  · have hcast := congrArg (Int.cast (R := ℝ)) (h ρ)
    rwa [cast_divisorOfSupportFunction_apply, cast_divisorOfSupportFunction_apply, neg_inj] at hcast
  · rw [cast_divisorOfSupportFunction_apply, cast_divisorOfSupportFunction_apply, h ρ]

/-- The Cartier divisor associated with `Φ.ofCharacter m` is `Φ.principalDivisorHom m`. -/
@[simp, grind =]
theorem divisorOfSupportFunction_ofCharacter (Φ : Fan i) (m : N →+ ℤ) :
    Φ.divisorOfSupportFunction (Φ.ofCharacter m) = Φ.principalDivisorHom m := by
  ext ρ; apply Int.cast_injective (α := ℝ); simp

/-- Composition of `Φ.divisorOfSupportFunction` with `Φ.ofCharacterHom` is
`Φ.principalDivisorHom`. -/
@[simp]
theorem divisorOfSupportFunction_comp_ofCharacterHom (Φ : Fan i) :
    Φ.divisorOfSupportFunction.comp Φ.ofCharacterHom = Φ.principalDivisorHom :=
  AddMonoidHom.ext Φ.divisorOfSupportFunction_ofCharacter

/-- `D_ψ` is a principal character divisor iff `ψ` is a global linear character. -/
theorem divisorOfSupportFunction_mem_range_principalDivisorHom_iff (Φ : Fan i)
    (ψ : SupportFunction Φ) :
    Φ.divisorOfSupportFunction ψ ∈ Φ.principalDivisorHom.range ↔ ψ ∈ Φ.ofCharacterHom.range :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, Φ.divisorOfSupportFunction_injective
    (by rw [ofCharacterHom_apply, divisorOfSupportFunction_ofCharacter, hm])⟩,
   fun ⟨m, hm⟩ ↦ hm ▸ ⟨m, (Φ.divisorOfSupportFunction_ofCharacter m).symm⟩⟩

/-- Cone-by-cone Cartier criterion for membership in `Φ.divisorOfSupportFunction.range`. -/
theorem mem_range_divisorOfSupportFunction_iff (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    D ∈ Φ.divisorOfSupportFunction.range ↔
      ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
        ∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ, hσ⟩ → m (Φ.rayGenerator ρ) = -D ρ := by
  constructor
  · rintro ⟨ψ, rfl⟩ σ hσ
    obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
    exact ⟨m, fun ρ hρ ↦ by
      rw [divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ⟩) hm hρ, neg_neg]⟩
  · intro h
    classical
    choose m hm using h
    have hglue : ∀ {σ τ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) {x : V},
        x ∈ σ → x ∈ τ →
        Φ.lattice.realCharacter (m σ hσ) x = Φ.lattice.realCharacter (m τ hτ) x := by
      intro σ τ hσ hτ x hxσ hxτ
      have hστ : σ ⊓ τ ∈ Φ.cones := Φ.inf_mem hσ hτ
      have hx_inf : x ∈ PointedCone.hull ℝ
          ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ ⊓ τ, hστ⟩}) := by
        rw [Φ.hull_rayGenerator_eq_cone ⟨σ ⊓ τ, hστ⟩]; exact ⟨hxσ, hxτ⟩
      have hker : ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ ⊓ τ, hστ⟩}) ⊆
          LinearMap.ker (Φ.lattice.realCharacter (m σ hσ) - Φ.lattice.realCharacter (m τ hτ)) := by
        rintro _ ⟨ρ, hρ, rfl⟩
        have hρσ : ρ.toCone ≤ ⟨σ, hσ⟩ := hρ.trans (Subtype.coe_le_coe.1 inf_le_left)
        have hρτ : ρ.toCone ≤ ⟨τ, hτ⟩ := hρ.trans (Subtype.coe_le_coe.1 inf_le_right)
        simp [Function.comp_apply, hm σ hσ ρ hρσ, hm τ hτ ρ hρτ]
      exact sub_eq_zero.1 (Submodule.span_le.2 hker (PointedCone.hull_le_span ℝ _ hx_inf))
    let ψ : SupportFunction Φ :=
      { toFun := fun y ↦
          let hmem := Φ.mem_support.1 y.property
          Φ.lattice.realCharacter (m hmem.choose hmem.choose_spec.1) y.val
        exists_character := fun σ hσ ↦ ⟨m σ hσ, fun x hx ↦ by
          let hmem := Φ.mem_support.1 (Φ.subset_support hσ hx)
          exact hglue hmem.choose_spec.1 hσ hmem.choose_spec.2 hx⟩ }
    refine ⟨ψ, ?_⟩
    ext ρ
    have hψσ : ∀ (x : V) (hx : x ∈ ρ.toCone.val),
        ψ ⟨x, Φ.subset_support ρ.toCone.property hx⟩ =
          Φ.lattice.realCharacter (m ρ.toCone.val ρ.toCone.property) x := fun x hx ↦ by
      let hmem := Φ.mem_support.1 (Φ.subset_support ρ.toCone.property hx)
      exact hglue hmem.choose_spec.1 ρ.toCone.property hmem.choose_spec.2 hx
    rw [divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ρ.toCone) hψσ le_rfl,
      hm ρ.toCone.val ρ.toCone.property ρ le_rfl, neg_neg]

/-- The toric Picard group `Pic(Φ)` of support functions modulo global linear characters. -/
abbrev ToricPicardGroup (Φ : Fan i) : Type _ := SupportFunction Φ ⧸ Φ.ofCharacterHom.range

/-- Quotient projection from `SupportFunction Φ` to `Φ.ToricPicardGroup`. -/
noncomputable def toToricPicardGroup (Φ : Fan i) : SupportFunction Φ →+ Φ.ToricPicardGroup :=
  QuotientAddGroup.mk' Φ.ofCharacterHom.range

/-- Definitional unfolding of `Φ.toToricPicardGroup`. -/
theorem toToricPicardGroup_def (Φ : Fan i) :
    Φ.toToricPicardGroup = QuotientAddGroup.mk' Φ.ofCharacterHom.range := (rfl)

/-- The quotient projection `Φ.toToricPicardGroup` is surjective. -/
theorem toToricPicardGroup_surjective (Φ : Fan i) : Function.Surjective Φ.toToricPicardGroup :=
  QuotientAddGroup.mk'_surjective Φ.ofCharacterHom.range

/-- The kernel of `Φ.toToricPicardGroup` is the subgroup of global linear character functions. -/
@[simp]
theorem ker_toToricPicardGroup (Φ : Fan i) :
    Φ.toToricPicardGroup.ker = Φ.ofCharacterHom.range :=
  QuotientAddGroup.ker_mk' Φ.ofCharacterHom.range

/-- A support function vanishes in `Φ.ToricPicardGroup` iff it comes from a global character. -/
@[simp, grind =]
theorem toToricPicardGroup_eq_zero_iff (Φ : Fan i) {ψ : SupportFunction Φ} :
    Φ.toToricPicardGroup ψ = 0 ↔ ψ ∈ Φ.ofCharacterHom.range := by
  rw [← AddMonoidHom.mem_ker, ker_toToricPicardGroup]

/-- Every global character support function represents `0` in `Φ.ToricPicardGroup`. -/
@[simp, grind =]
theorem toToricPicardGroup_ofCharacter (Φ : Fan i) (m : N →+ ℤ) :
    Φ.toToricPicardGroup (Φ.ofCharacter m) = 0 := (Φ.toToricPicardGroup_eq_zero_iff).2 ⟨m, rfl⟩

/-- Canonical homomorphism from the toric Picard group `Pic(Φ)` into `Cl(Φ)`. -/
noncomputable def picardToClassGroupHom (Φ : Fan i) : Φ.ToricPicardGroup →+ Φ.ToricClassGroup :=
  QuotientAddGroup.lift Φ.ofCharacterHom.range
    (Φ.toToricClassGroup.comp Φ.divisorOfSupportFunction) (by rintro _ ⟨m, rfl⟩; simp)

/-- Evaluation of `Φ.picardToClassGroupHom` on a Picard class `Φ.toToricPicardGroup ψ`. -/
@[simp, grind =]
theorem picardToClassGroupHom_toToricPicardGroup (Φ : Fan i) (ψ : SupportFunction Φ) :
    Φ.picardToClassGroupHom (Φ.toToricPicardGroup ψ) =
      Φ.toToricClassGroup (Φ.divisorOfSupportFunction ψ) := (rfl)

/-- The canonical map `Pic(Φ) → Cl(Φ)` is injective for every finite fan `Φ`. -/
theorem picardToClassGroupHom_injective (Φ : Fan i) :
    Function.Injective Φ.picardToClassGroupHom := by
  rw [injective_iff_map_eq_zero]; intro p hp
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
  rwa [picardToClassGroupHom_toToricPicardGroup, toToricClassGroup_eq_zero_iff,
    divisorOfSupportFunction_mem_range_principalDivisorHom_iff, ← toToricPicardGroup_eq_zero_iff]
    at hp

/-- On the affine fan `ofCone hi hσ` of a single toric cone, `ToricPicardGroup` is trivial. -/
instance subsingleton_toricPicardGroup_ofCone (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) :
    Subsingleton (ofCone hi hσ).ToricPicardGroup := by
  refine ⟨fun p q ↦ ?_⟩
  suffices ∀ r : (ofCone hi hσ).ToricPicardGroup, r = 0 by rw [this p, this q]
  intro r
  obtain ⟨ψ, rfl⟩ := (ofCone hi hσ).toToricPicardGroup_surjective r
  obtain ⟨m, hm⟩ := ψ.exists_character σ ((mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl σ))
  rw [toToricPicardGroup_eq_zero_iff]
  refine ⟨-m, SupportFunction.ext fun ⟨x, hx⟩ ↦ ?_⟩
  have hxσ : x ∈ σ := by rwa [support_ofCone hi hσ] at hx
  simpa using (hm x hxσ).symm

/-- On a regular fan, every torus-invariant Weil divisor is Cartier. -/
theorem divisorOfSupportFunction_surjective {Φ : Fan i} (hΦ : Φ.IsRegular) :
    Function.Surjective Φ.divisorOfSupportFunction := by
  intro D
  rw [← AddMonoidHom.mem_range, mem_range_divisorOfSupportFunction_iff]
  intro σ hσ
  obtain ⟨l, b, hb⟩ := (Φ.isRegular_iff.1 hΦ σ hσ).exists_basis_sum
  let m : N →+ ℤ :=
    (b.constr ℤ (Sum.elim (fun r : ToricRay σ ↦ -D (Ray.ofToricRay Φ ⟨σ, hσ⟩ r))
      (fun _ : Fin l ↦ (0 : ℤ)))).toAddMonoidHom
  refine ⟨m, fun ρ hρ ↦ ?_⟩
  let r : ToricRay σ := ρ.toToricRay Φ ⟨σ, hσ⟩ hρ
  have hgen : Φ.rayGenerator ρ = b (Sum.inl r) := by
    rw [← Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ hρ]
    exact ((hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)).symm
  have hray : Ray.ofToricRay Φ ⟨σ, hσ⟩ r = ρ := by
    have h1 := congrArg Subtype.val ((Φ.rayEquiv ⟨σ, hσ⟩).symm_apply_apply ⟨ρ, hρ⟩)
    rw [rayEquiv_apply, rayEquiv_symm_apply] at h1; exact h1
  change (b.constr ℤ _) (Φ.rayGenerator ρ) = -D ρ
  rw [hgen, Module.Basis.constr_basis, Sum.elim_inl, hray]

/-- On a regular fan, `Φ.divisorOfSupportFunction` is bijective. -/
theorem divisorOfSupportFunction_bijective {Φ : Fan i} (hΦ : Φ.IsRegular) :
    Function.Bijective Φ.divisorOfSupportFunction :=
  ⟨Φ.divisorOfSupportFunction_injective, Φ.divisorOfSupportFunction_surjective hΦ⟩

/-- Additive group isomorphism `SupportFunction Φ ≃+ (Φ.Ray →₀ ℤ)` for a regular fan `Φ`. -/
noncomputable def supportFunctionEquivDivisor (Φ : Fan i) (hΦ : Φ.IsRegular) :
    SupportFunction Φ ≃+ (Φ.Ray →₀ ℤ) :=
  AddEquiv.ofBijective Φ.divisorOfSupportFunction (Φ.divisorOfSupportFunction_bijective hΦ)

/-- Forward action of `Φ.supportFunctionEquivDivisor hΦ` is `Φ.divisorOfSupportFunction`. -/
@[simp, grind =]
theorem supportFunctionEquivDivisor_apply (Φ : Fan i) (hΦ : Φ.IsRegular) (ψ : SupportFunction Φ) :
    Φ.supportFunctionEquivDivisor hΦ ψ = Φ.divisorOfSupportFunction ψ := (rfl)

/-- `Φ.divisorOfSupportFunction` is a left inverse to `(Φ.supportFunctionEquivDivisor hΦ).symm`. -/
@[simp, grind =]
theorem divisorOfSupportFunction_supportFunctionEquivDivisor_symm (Φ : Fan i) (hΦ : Φ.IsRegular)
    (D : Φ.Ray →₀ ℤ) :
    Φ.divisorOfSupportFunction ((Φ.supportFunctionEquivDivisor hΦ).symm D) = D :=
  (Φ.supportFunctionEquivDivisor hΦ).apply_symm_apply D

/-- Value of `(Φ.supportFunctionEquivDivisor hΦ).symm D` on the primitive generator of ray `ρ`. -/
@[simp, grind =]
theorem supportFunctionEquivDivisor_symm_apply_rayGenerator (Φ : Fan i) (hΦ : Φ.IsRegular)
    (D : Φ.Ray →₀ ℤ) (ρ : Φ.Ray) :
    (Φ.supportFunctionEquivDivisor hΦ).symm D ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ =
      -(D ρ : ℝ) := by
  have h := Φ.cast_divisorOfSupportFunction_apply ((Φ.supportFunctionEquivDivisor hΦ).symm D) ρ
  rw [divisorOfSupportFunction_supportFunctionEquivDivisor_symm] at h; linarith

/-- On a regular fan, the canonical homomorphism `Pic(Φ) → Cl(Φ)` is surjective. -/
theorem picardToClassGroupHom_surjective {Φ : Fan i} (hΦ : Φ.IsRegular) :
    Function.Surjective Φ.picardToClassGroupHom := fun c ↦ by
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
  obtain ⟨ψ, rfl⟩ := Φ.divisorOfSupportFunction_surjective hΦ D
  exact ⟨Φ.toToricPicardGroup ψ, rfl⟩

/-- Additive group isomorphism `Φ.ToricPicardGroup ≃+ Φ.ToricClassGroup` for a regular fan `Φ`. -/
noncomputable def toricPicardEquivClassGroup (Φ : Fan i) (hΦ : Φ.IsRegular) :
    Φ.ToricPicardGroup ≃+ Φ.ToricClassGroup :=
  AddEquiv.ofBijective Φ.picardToClassGroupHom
    ⟨Φ.picardToClassGroupHom_injective, Φ.picardToClassGroupHom_surjective hΦ⟩

/-- Forward action of `Φ.toricPicardEquivClassGroup hΦ` is `Φ.picardToClassGroupHom`. -/
@[simp, grind =]
theorem toricPicardEquivClassGroup_apply (Φ : Fan i) (hΦ : Φ.IsRegular)
    (p : Φ.ToricPicardGroup) :
    Φ.toricPicardEquivClassGroup hΦ p = Φ.picardToClassGroupHom p := (rfl)

/-- Action of `Φ.toricPicardEquivClassGroup hΦ` on a Picard class `Φ.toToricPicardGroup ψ`. -/
@[grind =]
theorem toricPicardEquivClassGroup_toToricPicardGroup (Φ : Fan i) (hΦ : Φ.IsRegular)
    (ψ : SupportFunction Φ) :
    Φ.toricPicardEquivClassGroup hΦ (Φ.toToricPicardGroup ψ) =
      Φ.toToricClassGroup (Φ.divisorOfSupportFunction ψ) := (rfl)

/-- For any simplicial toric cone in an integral lattice, the real images of its primitive ray
generators are linearly independent over `ℝ`. -/
theorem linearIndependent_primitiveGenerator_of_isSimplicial (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (hsim : σ.IsSimplicial) :
    LinearIndependent ℝ (fun r : ToricRay σ ↦ i (primitiveGenerator hi hσ r)) := by
  classical
  have _ := ToricRay.finite_of_fg hσ.fg
  let _ := Fintype.ofFinite (ToricRay σ)
  let W : Submodule ℝ V := Submodule.span ℝ (σ : Set V)
  let u : ToricRay σ → W := fun r ↦
    ⟨i (primitiveGenerator hi hσ r),
      Submodule.subset_span (r.val.isFaceOf.le (primitiveGenerator_mem hi hσ r))⟩
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    have hmap : Submodule.map W.subtype (Submodule.span ℝ (Set.range u)) = W := by
      refine le_antisymm (Submodule.map_subtype_le W _) ?_
      rw [Submodule.map_span]
      have himg : W.subtype '' Set.range u = i '' Set.range (primitiveGenerator hi hσ) := by
        ext x; simp only [Set.mem_image, Set.mem_range]; constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨primitiveGenerator hi hσ r, ⟨r, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨u r, ⟨r, rfl⟩, rfl⟩
      rw [himg]
      refine Submodule.span_le.2 fun x hx ↦ ?_
      rw [← hσ.hull_primitiveGenerator hi] at hx
      exact PointedCone.hull_le_span ℝ _ hx
    exact (Submodule.map_injective_of_injective W.subtype_injective
      (hmap.trans (Submodule.map_subtype_top W).symm)).ge
  have hcard : Fintype.card (ToricRay σ) = Module.finrank ℝ W := by
    simpa [W, Nat.card_eq_fintype_card] using
      (finrank_span_face_eq_card_rays_of_isSimplicial hsim ⟨σ, PointedCone.IsFaceOf.refl σ⟩).symm
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard).map' W.subtype
    (LinearMap.ker_eq_bot.2 W.subtype_injective)

/-- On any finite simplicial fan `Φ`, every torus-invariant Weil divisor `D` has a positive natural
multiple `k • D` (`0 < k`) in `Φ.divisorOfSupportFunction.range`. -/
theorem exists_pos_nsmul_mem_range_divisorOfSupportFunction {Φ : Fan i}
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (D : Φ.Ray →₀ ℤ) :
    ∃ k : ℕ, 0 < k ∧ k • D ∈ Φ.divisorOfSupportFunction.range := by
  classical
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  let _ : Fintype Φ.cones := Fintype.ofFinite Φ.cones
  have hcone : ∀ σ : Φ.cones, ∃ (k : ℕ) (m : N →+ ℤ), 0 < k ∧
      ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = -(k • D) ρ := fun σ ↦ by
    let v : ToricRay σ.val → N := primitiveGenerator Φ.lattice (Φ.isToricCone σ.property)
    have hliℤ : LinearIndependent ℤ v :=
      (linearIndependent_comp_iff_of_liftBaseChange_injective
        Φ.lattice.isBaseChange.liftBaseChange_injective).1
        (linearIndependent_primitiveGenerator_of_isSimplicial Φ.lattice (Φ.isToricCone σ.property)
          (hsim σ.val σ.property))
    let L : Submodule ℤ N := Submodule.span ℤ (Set.range v)
    let bV : Module.Basis (ToricRay σ.val) ℤ L := Module.Basis.span hliℤ
    let f₀ : L →ₗ[ℤ] ℤ := bV.constr ℤ (fun r ↦ -D (Ray.ofToricRay Φ σ r))
    let ⟨s, bN, bL, emb, a, snf⟩ := L.smithNormalForm (Module.Free.chooseBasis ℤ N)
    let k : ℕ := ∏ t : Fin s, (a t).natAbs
    have ha_ne : ∀ t : Fin s, a t ≠ 0 := fun t h0 ↦
      Module.Basis.ne_zero bL t (Subtype.coe_injective (by simp [snf t, h0]))
    have hk_pos : 0 < k := Finset.prod_pos fun t _ ↦ Int.natAbs_pos.2 (ha_ne t)
    have hdvd : ∀ t : Fin s, a t ∣ (k : ℤ) := fun t ↦
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)))
    let gVal : _ → ℤ := fun j ↦
      if hj : ∃ t : Fin s, emb t = j then ((k : ℤ) / a hj.choose) * f₀ (bL hj.choose) else 0
    let mLin : N →ₗ[ℤ] ℤ := bN.constr ℤ gVal
    have hmL : ∀ x : L, mLin (x : N) = (k : ℤ) * f₀ x := fun x ↦ by
      have hrepr : x = ∑ t : Fin s, bL.repr x t • bL t := (bL.sum_repr x).symm
      conv_lhs => rw [hrepr]
      conv_rhs => rw [hrepr]
      rw [Submodule.coe_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, map_zsmul, map_zsmul, snf t, map_zsmul]
      have hex : ∃ t' : Fin s, emb t' = emb t := ⟨t, rfl⟩
      have hg : mLin (bN (emb t)) = ((k : ℤ) / a t) * f₀ (bL t) := by
        change (bN.constr ℤ gVal) (bN (emb t)) = _
        rw [Module.Basis.constr_basis]
        change (if hj : ∃ t' : Fin s, emb t' = emb t then
          ((k : ℤ) / a hj.choose) * f₀ (bL hj.choose) else 0) = _
        rw [dite_eq_left hex, show hex.choose = t from emb.injective hex.choose_spec]
      rw [hg, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      have hmul : a t * ((k : ℤ) / a t) = (k : ℤ) := Int.mul_ediv_cancel' (hdvd t)
      calc
        bL.repr x t * (a t * ((k : ℤ) / a t * f₀ (bL t))) =
            bL.repr x t * ((a t * ((k : ℤ) / a t)) * f₀ (bL t)) := by ring
        _ = bL.repr x t * ((k : ℤ) * f₀ (bL t)) := by rw [hmul]
        _ = (k : ℤ) * (bL.repr x t * f₀ (bL t)) := by ring
    refine ⟨k, mLin.toAddMonoidHom, hk_pos, fun ρ hρ ↦ ?_⟩
    let r : ToricRay σ.val := ρ.toToricRay Φ σ hρ
    have hvρ : Φ.rayGenerator ρ = v r := (Φ.primitiveGenerator_toToricRay σ ρ hρ).symm
    have hray : Ray.ofToricRay Φ σ r = ρ := by
      have h1 := congrArg Subtype.val ((Φ.rayEquiv σ).symm_apply_apply ⟨ρ, hρ⟩)
      rw [rayEquiv_apply, rayEquiv_symm_apply] at h1; exact h1
    have hf₀r : f₀ ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩ = -D ρ := by
      have hbVr : (⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩ : L) = bV r :=
        Subtype.ext (Module.Basis.coe_span_apply hliℤ r).symm
      rw [hbVr]; change (bV.constr ℤ _) (bV r) = -D ρ
      rw [Module.Basis.constr_basis, hray]
    change mLin (Φ.rayGenerator ρ) = -(k • D) ρ
    rw [hvρ, hmL ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩, hf₀r, FunLike.coe_smul, Pi.smul_apply,
      nsmul_eq_mul, mul_neg]
  choose kσ mσ hkσ hmσ using hcone
  let k : ℕ := ∏ σ : Φ.cones, kσ σ
  refine ⟨k, Finset.prod_pos fun σ _ ↦ hkσ σ,
    (Φ.mem_range_divisorOfSupportFunction_iff (k • D)).2 fun σ hσ ↦ ?_⟩
  let σc : Φ.cones := ⟨σ, hσ⟩
  let q : ℕ := ∏ τ ∈ Finset.univ.erase σc, kσ τ
  have hkq : q * kσ σc = k := Finset.prod_erase_mul Finset.univ kσ (Finset.mem_univ σc)
  refine ⟨q • mσ σc, fun ρ hρ ↦ ?_⟩
  simp only [AddMonoidHom.smul_apply, hmσ σc ρ hρ, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul]
  push_cast [← hkq]; ring

/-- On any finite simplicial fan `Φ`, every class in `Φ.ToricClassGroup` has a positive natural
multiple in `Φ.picardToClassGroupHom.range`. -/
theorem exists_pos_nsmul_mem_range_picardToClassGroupHom {Φ : Fan i}
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (c : Φ.ToricClassGroup) :
    ∃ k : ℕ, 0 < k ∧ k • c ∈ Φ.picardToClassGroupHom.range := by
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
  obtain ⟨k, hk, ψ, hψ⟩ := exists_pos_nsmul_mem_range_divisorOfSupportFunction hsim D
  exact ⟨k, hk, Φ.toToricPicardGroup ψ,
    by rw [picardToClassGroupHom_toToricPicardGroup, hψ, map_nsmul]⟩

end CartierDivisors

end TauCeti.Toric.Fan
