module

public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Balanced-Product Functoriality, Monoidal Structure, and Subgroup Untwisting

This module extends `TauCeti.BalancedProduct` with joint equivariant functoriality, monoidal
equivalences, and subgroup untwisting:

1. **Balanced-product functoriality and monoidal equivalences**: joint equivariant `map`,
   `mapLeft`, `equivCongr`, `homeomorphCongr`, involutive symmetry `equivComm` and
   `homeomorphComm`, left regular contraction `equivSelfLeft` and `homeomorphSelfLeft`, and
   commuting associativity `assoc : (E ×_G Y) ×_H Z ≃ E ×_G (Y ×_H Z)`.
2. **Subgroup untwisting of balanced products**: for `P : Subgroup G` and a left `G`-set `X`,
   `subgroupUntwistEquiv : BalancedProduct P G X ≃ (G ⧸ P) × X` sending `[g, x]_P` to
   `(g⁻¹ P, g⁻¹ • x)` with inverse `(q P, y) ↦ [q⁻¹, q⁻¹ • y]_P`, its homeomorphism upgrade
   `subgroupUntwistHomeomorph`, and preservation of `Nontrivial`.

## Main declarations

- `TauCeti.BalancedProduct.map`, `TauCeti.BalancedProduct.mapLeft`,
  `TauCeti.BalancedProduct.equivCongr`, `TauCeti.BalancedProduct.homeomorphCongr`,
  `TauCeti.BalancedProduct.equivComm`, `TauCeti.BalancedProduct.homeomorphComm`,
  `TauCeti.BalancedProduct.equivSelfLeft`, `TauCeti.BalancedProduct.homeomorphSelfLeft`,
  `TauCeti.BalancedProduct.instMulActionRight`, `TauCeti.BalancedProduct.mulActionLeft`,
  `TauCeti.BalancedProduct.assoc`, `TauCeti.BalancedProduct.subgroupUntwistEquiv`,
  `TauCeti.BalancedProduct.subgroupUntwistHomeomorph`,
  `TauCeti.BalancedProduct.instNontrivialSubgroupUntwist`.
-/

public section

open Topology

namespace TauCeti.BalancedProduct

section Functoriality

/-- Given a group homomorphism `φ : G →* G'` and `φ`-equivariant maps `f : E → E'` and
`k : A → A'`, the induced balanced-product map `E ×_G A → E' ×_{G'} A'` sending
`[e, a]_G ↦ [f e, k a]_{G'}`. -/
def map {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G →* G') (f : E → E') (k : A → A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    BalancedProduct G E A → BalancedProduct G' E' A' :=
  Quotient.map' (Prod.map f k) fun _ _ ⟨g, hg⟩ ↦
    ⟨φ g, by rw [← hg]; exact Prod.ext (hf g _).symm (hk g _).symm⟩

/-- Structural unfolding of `TauCeti.BalancedProduct.map` via `Quotient.map'` on pairs. -/
theorem map_def {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G →* G') (f : E → E') (k : A → A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    map φ f k hf hk =
      Quotient.map'
        (s₁ := MulAction.orbitRel G (E × A)) (s₂ := MulAction.orbitRel G' (E' × A'))
        (Prod.map f k) fun _ _ ⟨g, hg⟩ ↦
          ⟨φ g, by rw [← hg]; exact Prod.ext (hf g _).symm (hk g _).symm⟩ :=
  (rfl)

/-- `TauCeti.BalancedProduct.map` sends the class `mk G e a` to `mk G' (f e) (k a)`. -/
@[simp, grind =]
theorem map_mk {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G →* G') (f : E → E') (k : A → A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (e : E) (a : A) :
    map φ f k hf hk (mk G e a) = mk G' (f e) (k a) :=
  (rfl)

/-- `TauCeti.BalancedProduct.map` sends identity maps along `MonoidHom.id G` to `id`. -/
@[simp]
theorem map_id {G E A : Type*} [Group G] [MulAction G E] [MulAction G A] :
    map (MonoidHom.id G) (id : E → E) (id : A → A) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) = id :=
  funext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- `TauCeti.BalancedProduct.map` respects composition of group homomorphisms and equivariant maps.
-/
theorem map_comp {G G' G'' E E' E'' A A' A'' : Type*}
    [Group G] [Group G'] [Group G'']
    [MulAction G E] [MulAction G A]
    [MulAction G' E'] [MulAction G' A']
    [MulAction G'' E''] [MulAction G'' A'']
    (φ' : G' →* G'') (f' : E' → E'') (k' : A' → A'')
    (hf' : ∀ (g' : G') (e' : E'), f' (g' • e') = φ' g' • f' e')
    (hk' : ∀ (g' : G') (a' : A'), k' (g' • a') = φ' g' • k' a')
    (φ : G →* G') (f : E → E') (k : A → A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    map (φ'.comp φ) (f' ∘ f) (k' ∘ k)
        (fun g e ↦ by simp only [Function.comp_apply, MonoidHom.comp_apply, hf, hf'])
        (fun g a ↦ by simp only [Function.comp_apply, MonoidHom.comp_apply, hk, hk']) =
      map φ' f' k' hf' hk' ∘ map φ f k hf hk :=
  funext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- When `f` and `k` are continuous on topological spaces, the induced balanced-product map
`TauCeti.BalancedProduct.map φ f k hf hk` is continuous (with no continuity hypotheses on the group
actions). -/
theorem continuous_map {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace E'] [TopologicalSpace A']
    (φ : G →* G') (f : E → E') (k : A → A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (hfc : Continuous f) (hkc : Continuous k) :
    Continuous (map φ f k hf hk) :=
  (hfc.prodMap hkc).quotient_map' _

/-- An equivariant map in the left factor induces a map of balanced products fixing the right
factor. -/
def mapLeft {G E E' A : Type*} [Group G] [MulAction G E] [MulAction G E'] [MulAction G A]
    (f : E → E') (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) :
    BalancedProduct G E A → BalancedProduct G E' A :=
  map (MonoidHom.id G) f id hf (fun _ _ ↦ rfl)

/-- Evaluation of the left functoriality map `mapLeft f hf` on a balanced-product class. -/
@[simp, grind =]
theorem mapLeft_mk {G E E' A : Type*} [Group G] [MulAction G E] [MulAction G E'] [MulAction G A]
    (f : E → E') (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) (e : E) (a : A) :
    mapLeft f hf (mk G e a) = mk G (f e) a :=
  (rfl)

private theorem symm_map_smul {G G' E E' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G' E']
    (φ : G ≃* G') (f : E ≃ E')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (g' : G') (e' : E') :
    f.symm (g' • e') = φ.symm.toMonoidHom g' • f.symm e' :=
  f.injective <| by
    rw [f.apply_symm_apply, hf, MulEquiv.coe_toMonoidHom, φ.apply_symm_apply, f.apply_symm_apply]

/-- Given a group isomorphism `φ : G ≃* G'` and `φ`-equivariant bijections `f : E ≃ E'` and
`k : A ≃ A'`, the induced bijection `BalancedProduct G E A ≃ BalancedProduct G' E' A'`. -/
def equivCongr {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G ≃* G') (f : E ≃ E') (k : A ≃ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    BalancedProduct G E A ≃ BalancedProduct G' E' A' where
  toFun := map φ.toMonoidHom f k hf hk
  invFun := map φ.symm.toMonoidHom f.symm k.symm
    (symm_map_smul φ f hf) (symm_map_smul φ k hk)
  left_inv z := Quotient.inductionOn z fun ⟨e, a⟩ ↦ by
    change mk G (f.symm (f e)) (k.symm (k a)) = mk G e a
    simp
  right_inv z' := Quotient.inductionOn z' fun ⟨e', a'⟩ ↦ by
    change mk G' (f (f.symm e')) (k (k.symm a')) = mk G' e' a'
    simp

/-- Forward evaluation of `equivCongr` on a balanced-product class `mk G e a`. -/
@[simp, grind =]
theorem equivCongr_mk {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G ≃* G') (f : E ≃ E') (k : A ≃ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (e : E) (a : A) :
    equivCongr φ f k hf hk (mk G e a) = mk G' (f e) (k a) :=
  (rfl)

/-- Inverse evaluation of `equivCongr` on a balanced-product class `mk G' e' a'`. -/
@[simp, grind =]
theorem equivCongr_symm_mk {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    (φ : G ≃* G') (f : E ≃ E') (k : A ≃ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (e' : E') (a' : A') :
    (equivCongr φ f k hf hk).symm (mk G' e' a') = mk G (f.symm e') (k.symm a') :=
  (rfl)

/-- Given `φ : G ≃* G'` and `φ`-equivariant homeomorphisms `f : E ≃ₜ E'` and
`k : A ≃ₜ A'`, the induced homeomorphism
`BalancedProduct G E A ≃ₜ BalancedProduct G' E' A'`. -/
def homeomorphCongr {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace E'] [TopologicalSpace A']
    (φ : G ≃* G') (f : E ≃ₜ E') (k : A ≃ₜ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    BalancedProduct G E A ≃ₜ BalancedProduct G' E' A' where
  toEquiv := equivCongr φ f.toEquiv k.toEquiv hf hk
  continuous_toFun := continuous_map φ.toMonoidHom f k hf hk f.continuous k.continuous
  continuous_invFun := continuous_map φ.symm.toMonoidHom f.symm k.symm
    (symm_map_smul φ f.toEquiv hf) (symm_map_smul φ k.toEquiv hk)
    f.symm.continuous k.symm.continuous

/-- The underlying equivalence of `homeomorphCongr` coincides with `equivCongr`. -/
@[simp]
theorem homeomorphCongr_toEquiv {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace E'] [TopologicalSpace A']
    (φ : G ≃* G') (f : E ≃ₜ E') (k : A ≃ₜ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a) :
    (homeomorphCongr φ f k hf hk).toEquiv = equivCongr φ f.toEquiv k.toEquiv hf hk :=
  (rfl)

/-- Forward evaluation of `homeomorphCongr` on a balanced-product class `mk G e a`. -/
@[simp, grind =]
theorem homeomorphCongr_mk {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace E'] [TopologicalSpace A']
    (φ : G ≃* G') (f : E ≃ₜ E') (k : A ≃ₜ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (e : E) (a : A) :
    homeomorphCongr φ f k hf hk (mk G e a) = mk G' (f e) (k a) :=
  (rfl)

/-- Inverse evaluation of `homeomorphCongr` on a balanced-product class `mk G' e' a'`. -/
@[simp, grind =]
theorem homeomorphCongr_symm_mk {G G' E E' A A' : Type*} [Group G] [Group G']
    [MulAction G E] [MulAction G A] [MulAction G' E'] [MulAction G' A']
    [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace E'] [TopologicalSpace A']
    (φ : G ≃* G') (f : E ≃ₜ E') (k : A ≃ₜ A')
    (hf : ∀ (g : G) (e : E), f (g • e) = φ g • f e)
    (hk : ∀ (g : G) (a : A), k (g • a) = φ g • k a)
    (e' : E') (a' : A') :
    (homeomorphCongr φ f k hf hk).symm (mk G' e' a') = mk G (f.symm e') (k.symm a') :=
  (rfl)

end Functoriality

/-! ### Symmetry and left regular contraction -/

section SymmetryAndUnit

variable {G E A : Type*} [Group G] [MulAction G E] [MulAction G A]

/-- Canonical involutive symmetry bijection `E ×_G A ≃ A ×_G E` sending
`[e, a]_G ↦ [a, e]_G`. -/
def equivComm : BalancedProduct G E A ≃ BalancedProduct G A E where
  toFun := Quotient.map' Prod.swap fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; rfl⟩
  invFun := Quotient.map' Prod.swap fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; rfl⟩
  left_inv z := Quotient.inductionOn z fun ⟨_, _⟩ ↦ rfl
  right_inv z := Quotient.inductionOn z fun ⟨_, _⟩ ↦ rfl

/-- The balanced-product symmetry equivalence swaps `[e, a]` to `[a, e]`. -/
@[simp, grind =]
theorem equivComm_mk (e : E) (a : A) :
    equivComm (mk G e a) = mk G a e :=
  (rfl)

/-- The inverse of `TauCeti.BalancedProduct.equivComm` is `equivComm` in the swapped factors. -/
@[simp]
theorem equivComm_symm :
    (equivComm (G := G) (E := E) (A := A)).symm = equivComm (G := G) (E := A) (A := E) :=
  Equiv.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- `TauCeti.BalancedProduct.equivComm` is involutive: applying symmetry twice is the identity. -/
@[simp, grind =]
theorem equivComm_equivComm (z : BalancedProduct G E A) :
    equivComm (equivComm z) = z :=
  (equivComm (G := G) (E := E) (A := A)).left_inv z

/-- Symmetry `E ×_G A ≃ₜ A ×_G E` is a homeomorphism for arbitrary topological spaces `E` and
`A` (with no continuity assumptions on `G` or its actions). -/
def homeomorphComm [TopologicalSpace E] [TopologicalSpace A] :
    BalancedProduct G E A ≃ₜ BalancedProduct G A E where
  toEquiv := equivComm
  continuous_toFun :=
    continuous_swap.quotient_map' (s := MulAction.orbitRel G (E × A))
      (t := MulAction.orbitRel G (A × E)) fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; rfl⟩
  continuous_invFun :=
    continuous_swap.quotient_map' (s := MulAction.orbitRel G (A × E))
      (t := MulAction.orbitRel G (E × A)) fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg]; rfl⟩

/-- The underlying equivalence of `homeomorphComm` coincides with `equivComm`. -/
@[simp]
theorem homeomorphComm_toEquiv [TopologicalSpace E] [TopologicalSpace A] :
    (homeomorphComm (G := G) (E := E) (A := A)).toEquiv = equivComm :=
  (rfl)

/-- Forward evaluation of `homeomorphComm` swaps `[e, a]` to `[a, e]`. -/
@[simp, grind =]
theorem homeomorphComm_mk [TopologicalSpace E] [TopologicalSpace A] (e : E) (a : A) :
    homeomorphComm (mk G e a) = mk G a e :=
  (rfl)

/-- The inverse of `homeomorphComm` on `E ×_G A` is `homeomorphComm` on `A ×_G E`. -/
@[simp]
theorem homeomorphComm_symm [TopologicalSpace E] [TopologicalSpace A] :
    (homeomorphComm (G := G) (E := E) (A := A)).symm =
      homeomorphComm (G := G) (E := A) (A := E) :=
  Homeomorph.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- Left regular contraction `G ×_G A ≃ A` sending `[g, a]_G ↦ g⁻¹ • a`, with inverse
`a ↦ [1, a]_G`. -/
def equivSelfLeft : BalancedProduct G G A ≃ A where
  toFun := Quotient.lift (fun p : G × A ↦ p.1⁻¹ • p.2) fun _ _ ⟨g, hg⟩ ↦ by
    simp [← hg, mul_smul]
  invFun a := mk G 1 a
  left_inv z := Quotient.inductionOn z fun ⟨g, a⟩ ↦ by
    change mk G 1 (g⁻¹ • a) = mk G g a
    rw [← mk_smul_left g 1 a, smul_eq_mul, mul_one]
  right_inv a := by
    change (1 : G)⁻¹ • a = a
    simp

/-- `TauCeti.BalancedProduct.equivSelfLeft` sends `mk G g a` to `g⁻¹ • a`. -/
@[simp, grind =]
theorem equivSelfLeft_mk (g : G) (a : A) :
    equivSelfLeft (mk G g a) = g⁻¹ • a :=
  (rfl)

/-- The inverse of `TauCeti.BalancedProduct.equivSelfLeft` sends `a` to `mk G 1 a`. -/
@[simp, grind =]
theorem equivSelfLeft_symm_apply (a : A) :
    (equivSelfLeft (G := G) (A := A)).symm a = mk G 1 a :=
  (rfl)

/-- Left regular contraction `G ×_G A ≃ₜ A` upgrades to a homeomorphism whenever `G` and `A`
carry topologies with continuous inversion on `G` and continuous scalar action `G × A → A`. -/
def homeomorphSelfLeft [TopologicalSpace G] [TopologicalSpace A] [ContinuousInv G]
    [ContinuousSMul G A] : BalancedProduct G G A ≃ₜ A where
  toEquiv := equivSelfLeft
  continuous_toFun := (continuous_fst.inv.smul continuous_snd).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- The underlying equivalence of `homeomorphSelfLeft` coincides with `equivSelfLeft`. -/
@[simp]
theorem homeomorphSelfLeft_toEquiv [TopologicalSpace G] [TopologicalSpace A] [ContinuousInv G]
    [ContinuousSMul G A] :
    (homeomorphSelfLeft (G := G) (A := A)).toEquiv = equivSelfLeft :=
  (rfl)

/-- Forward evaluation of `homeomorphSelfLeft` sends `[g, a]` to `g⁻¹ • a`. -/
@[simp, grind =]
theorem homeomorphSelfLeft_mk [TopologicalSpace G] [TopologicalSpace A] [ContinuousInv G]
    [ContinuousSMul G A] (g : G) (a : A) :
    homeomorphSelfLeft (mk G g a) = g⁻¹ • a :=
  (rfl)

/-- Inverse evaluation of `homeomorphSelfLeft` sends `a` to `[1, a]`. -/
@[simp, grind =]
theorem homeomorphSelfLeft_symm_apply [TopologicalSpace G] [TopologicalSpace A] [ContinuousInv G]
    [ContinuousSMul G A] (a : A) :
    (homeomorphSelfLeft (G := G) (A := A)).symm a = mk G 1 a :=
  (rfl)

end SymmetryAndUnit

/-! ### Commuting actions and associativity of balanced products -/

section Associativity

/-- When the left actions of `G` and `H` on `Y` commute (`[SMulCommClass G H Y]`), `H` acts from the
left on `E ×_G Y` through the right coordinate: `h • [e, y]_G = [e, h • y]_G`. Note that for
`H = Subgroup.center G` this agrees definitionally with `BalancedProduct`'s center action. -/
instance instMulActionRight {G H E Y : Type*} [Group G] [Group H]
    [MulAction G E] [MulAction G Y] [MulAction H Y] [SMulCommClass G H Y] :
    MulAction H (BalancedProduct G E Y) where
  smul h := mapRight (h • ·) fun g y ↦ (smul_comm g h y).symm
  one_smul z := Quotient.inductionOn z fun ⟨e, y⟩ ↦
    (mapRight_mk _ _ e y).trans (congrArg (mk G e) (one_smul H y))
  mul_smul h₁ h₂ z := Quotient.inductionOn z fun ⟨e, y⟩ ↦
    ((mapRight_mk _ _ e y).trans (congrArg (mk G e) (mul_smul h₁ h₂ y))).trans
      ((mapRight_mk _ _ e _).symm.trans (congrArg (mapRight _ _) (mapRight_mk _ _ e y).symm))

/-- The induced `H`-action on `E ×_G Y` acts on `[e, y]` via the second factor `y`. -/
@[simp]
theorem smul_mk_right {G H E Y : Type*} [Group G] [Group H]
    [MulAction G E] [MulAction G Y] [MulAction H Y] [SMulCommClass G H Y]
    (h : H) (e : E) (y : Y) :
    h • mk G e y = mk G e (h • y) :=
  mapRight_mk _ _ e y

/-- When the left actions of `G` and `H` on `Y` commute (`[SMulCommClass G H Y]`), `G` acts from the
left on `Y ×_H Z` through the left coordinate: `g • [y, z]_H = [g • y, z]_H`. Kept opt-in
(`@[instance_reducible] def`) so as not to form an overlapping diamond with `instMulActionRight`
when `G = H` is abelian and `E = Y = Z = G`. -/
@[instance_reducible]
def mulActionLeft {G H Y Z : Type*} [Group G] [Group H]
    [MulAction G Y] [MulAction H Y] [MulAction H Z] [SMulCommClass G H Y] :
    MulAction G (BalancedProduct H Y Z) where
  smul g := mapLeft (g • ·) fun h y ↦ smul_comm g h y
  one_smul w := Quotient.inductionOn w fun ⟨y, z⟩ ↦
    (mapLeft_mk _ _ y z).trans (congrArg (fun y' ↦ mk H y' z) (one_smul G y))
  mul_smul g₁ g₂ w := Quotient.inductionOn w fun ⟨y, z⟩ ↦
    ((mapLeft_mk _ _ y z).trans (congrArg (fun y' ↦ mk H y' z) (mul_smul g₁ g₂ y))).trans
      ((mapLeft_mk _ _ _ z).symm.trans (congrArg (mapLeft _ _) (mapLeft_mk _ _ y z).symm))

section WithLeftAction

attribute [local instance] mulActionLeft

/-- Evaluation of `TauCeti.BalancedProduct.mulActionLeft` on a balanced-product class. -/
theorem mulActionLeft_smul_mk {G H Y Z : Type*} [Group G] [Group H]
    [MulAction G Y] [MulAction H Y] [MulAction H Z] [SMulCommClass G H Y]
    (g : G) (y : Y) (z : Z) :
    g • mk H y z = mk H (g • y) z :=
  mapLeft_mk _ _ y z

/-- Canonical associativity bijection `(E ×_G Y) ×_H Z ≃ E ×_G (Y ×_H Z)` sending
`[[e, y]_G, z]_H ↦ [e, [y, z]_H]_G` for commuting left actions of `G` and `H` on `Y`. -/
def assoc {G H E Y Z : Type*} [Group G] [Group H]
    [MulAction G E] [MulAction G Y] [MulAction H Y] [MulAction H Z] [SMulCommClass G H Y] :
    BalancedProduct H (BalancedProduct G E Y) Z ≃
      BalancedProduct G E (BalancedProduct H Y Z) where
  toFun := Quotient.lift
    (fun p : BalancedProduct G E Y × Z ↦
      Quotient.liftOn p.1 (fun q : E × Y ↦ mk G q.1 (mk H q.2 p.2))
        fun ⟨e₁, y₁⟩ ⟨e₂, y₂⟩ ⟨g, hg⟩ ↦ by
          dsimp at hg ⊢
          injection hg with he hy
          subst he hy
          exact mk_eq_mk_iff.mpr ⟨g, rfl, mulActionLeft_smul_mk g y₂ p.2⟩)
    fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ ⟨h, hh⟩ ↦ by
      dsimp at hh ⊢
      injection hh with hu hz
      subst hu hz
      induction u₂ using Quotient.inductionOn with | h q =>
      rcases q with ⟨e, y⟩
      change Quotient.liftOn (h • mk G e y) _ _ = _
      rw [smul_mk_right]
      exact congrArg (mk G e) (mk_eq_mk_iff.mpr ⟨h, rfl, rfl⟩)
  invFun := Quotient.lift
    (fun p : E × BalancedProduct H Y Z ↦
      Quotient.liftOn p.2 (fun q : Y × Z ↦ mk H (mk G p.1 q.1) q.2)
        fun ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ ⟨h, hh⟩ ↦ by
          dsimp at hh ⊢
          injection hh with hy hz
          subst hy hz
          exact mk_eq_mk_iff.mpr ⟨h, smul_mk_right h p.1 y₂, rfl⟩)
    fun ⟨e₁, v₁⟩ ⟨e₂, v₂⟩ ⟨g, hg⟩ ↦ by
      dsimp at hg ⊢
      injection hg with he hv
      subst he hv
      induction v₂ using Quotient.inductionOn with | h q =>
      rcases q with ⟨y, z⟩
      change Quotient.liftOn (g • mk H y z) _ _ = _
      rw [mulActionLeft_smul_mk]
      exact congrArg (fun u ↦ mk H u z) (mk_eq_mk_iff.mpr ⟨g, rfl, rfl⟩)
  left_inv x := Quotient.inductionOn x fun ⟨u, _⟩ ↦
    Quotient.inductionOn u fun ⟨_, _⟩ ↦ rfl
  right_inv x := Quotient.inductionOn x fun ⟨_, v⟩ ↦
    Quotient.inductionOn v fun ⟨_, _⟩ ↦ rfl

/-- Forward evaluation of the balanced-product associator maps `[[e, y], z]` to `[e, [y, z]]`. -/
@[simp, grind =]
theorem assoc_mk {G H E Y Z : Type*} [Group G] [Group H]
    [MulAction G E] [MulAction G Y] [MulAction H Y] [MulAction H Z] [SMulCommClass G H Y]
    (e : E) (y : Y) (z : Z) :
    assoc (mk H (mk G e y) z) = mk G e (mk H y z) :=
  (rfl)

/-- Inverse evaluation of the balanced-product associator maps `[e, [y, z]]` to `[[e, y], z]`. -/
@[simp, grind =]
theorem assoc_symm_mk {G H E Y Z : Type*} [Group G] [Group H]
    [MulAction G E] [MulAction G Y] [MulAction H Y] [MulAction H Z] [SMulCommClass G H Y]
    (e : E) (y : Y) (z : Z) :
    (assoc (G := G) (H := H) (E := E) (Y := Y) (Z := Z)).symm (mk G e (mk H y z)) =
      mk H (mk G e y) z :=
  (rfl)

end WithLeftAction

end Associativity

/-! ### Subgroup untwisting of balanced products -/

section SubgroupUntwist

variable {G X : Type*} [Group G] [MulAction G X] (P : Subgroup G)

/-- Subgroup untwisting bijection `G ×_P X ≃ (G ⧸ P) × X` for `P : Subgroup G` and an ambient
left `G`-set `X`, sending `[g, x]_P ↦ (((g⁻¹ : G) : G ⧸ P), g⁻¹ • x)` with inverse
`((q : G ⧸ P), y) ↦ [q⁻¹, q⁻¹ • y]_P`. -/
def subgroupUntwistEquiv : BalancedProduct P G X ≃ (G ⧸ P) × X where
  toFun := Quotient.lift (fun p : G × X ↦ (((p.1⁻¹ : G) : G ⧸ P), p.1⁻¹ • p.2))
    fun ⟨g₁, x₁⟩ ⟨g₂, x₂⟩ ⟨p, hp⟩ ↦ by
      dsimp at hp ⊢
      injection hp with hg hx
      subst hg hx
      have hpG : (p • g₂)⁻¹ = g₂⁻¹ * (p : G)⁻¹ := by
        change ((p : G) * g₂)⁻¹ = g₂⁻¹ * (p : G)⁻¹
        exact mul_inv_rev (p : G) g₂
      ext
      · dsimp
        rw [hpG, QuotientGroup.eq]
        simp [p.property]
      · dsimp
        rw [hpG, mul_smul]
        change g₂⁻¹ • ((p : G)⁻¹ • ((p : G) • x₂)) = g₂⁻¹ • x₂
        simp
  invFun q := Quotient.liftOn' q.1 (fun g ↦ mk P g⁻¹ (g⁻¹ • q.2))
    fun g₁ g₂ h₁₂ ↦ by
      refine mk_eq_mk_iff.mpr
        ⟨⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h₁₂⟩, ?_, ?_⟩
      · change (g₁⁻¹ * g₂) * g₂⁻¹ = g₁⁻¹
        simp [mul_assoc]
      · change (g₁⁻¹ * g₂) • (g₂⁻¹ • q.2) = g₁⁻¹ • q.2
        rw [← mul_smul]
        simp [mul_assoc]
  left_inv z := Quotient.inductionOn z fun ⟨g, x⟩ ↦ by
    change mk P (g⁻¹)⁻¹ ((g⁻¹)⁻¹ • (g⁻¹ • x)) = mk P g x
    simp
  right_inv := fun ⟨q, y⟩ ↦ QuotientGroup.induction_on q fun g ↦ by
    change ((((g⁻¹)⁻¹ : G) : G ⧸ P), (g⁻¹)⁻¹ • (g⁻¹ • y)) = ((g : G ⧸ P), y)
    simp

/-- `TauCeti.BalancedProduct.subgroupUntwistEquiv` sends `mk P g x` to `((g⁻¹ : G ⧸ P), g⁻¹ • x)`.
-/
@[simp, grind =]
theorem subgroupUntwistEquiv_mk (g : G) (x : X) :
    subgroupUntwistEquiv P (mk P g x) = (((g⁻¹ : G) : G ⧸ P), g⁻¹ • x) :=
  (rfl)

/-- The inverse of `TauCeti.BalancedProduct.subgroupUntwistEquiv` sends `((q : G ⧸ P), y)` to
`mk P q⁻¹ (q⁻¹ • y)`. -/
@[simp, grind =]
theorem subgroupUntwistEquiv_symm_mk (q : G) (y : X) :
    (subgroupUntwistEquiv (X := X) P).symm ((q : G ⧸ P), y) = mk P q⁻¹ (q⁻¹ • y) :=
  (rfl)

/-- When `G` is a topological group acting continuously on a topological space `X`, subgroup
untwisting `G ×_P X ≃ₜ (G ⧸ P) × X` is a homeomorphism. -/
def subgroupUntwistHomeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [ContinuousSMul G X] :
    BalancedProduct P G X ≃ₜ (G ⧸ P) × X where
  toEquiv := subgroupUntwistEquiv P
  continuous_toFun := by
    have hq : IsQuotientMap (Quotient.mk (MulAction.orbitRel P (G × X))) := isQuotientMap_quot_mk
    rw [hq.continuous_iff]
    exact (continuous_quot_mk.comp continuous_fst.inv).prodMk
      (continuous_fst.inv.smul continuous_snd)
  continuous_invFun := by
    have hopen : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ P) :=
      QuotientGroup.isOpenQuotientMap_mk
    have hprod : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ P) (id : X → X)) :=
      (hopen.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hprod.continuous_iff]
    exact continuous_quot_mk.comp
      (continuous_fst.inv.prodMk (continuous_fst.inv.smul continuous_snd))

/-- The underlying equivalence of `subgroupUntwistHomeomorph P` is `subgroupUntwistEquiv P`. -/
@[simp]
theorem subgroupUntwistHomeomorph_toEquiv [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [ContinuousSMul G X] :
    (subgroupUntwistHomeomorph (X := X) P).toEquiv = subgroupUntwistEquiv P :=
  (rfl)

/-- Forward evaluation of `subgroupUntwistHomeomorph P` sends `[g, x]` to `(g⁻¹ P, g⁻¹ • x)`. -/
@[simp, grind =]
theorem subgroupUntwistHomeomorph_mk [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [ContinuousSMul G X] (g : G) (x : X) :
    subgroupUntwistHomeomorph P (mk P g x) = (((g⁻¹ : G) : G ⧸ P), g⁻¹ • x) :=
  (rfl)

/-- Inverse evaluation of `subgroupUntwistHomeomorph P` sends `(q P, y)` to `[q⁻¹, q⁻¹ • y]`. -/
@[simp, grind =]
theorem subgroupUntwistHomeomorph_symm_mk [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [ContinuousSMul G X] (q : G) (y : X) :
    (subgroupUntwistHomeomorph (X := X) P).symm ((q : G ⧸ P), y) = mk P q⁻¹ (q⁻¹ • y) :=
  (rfl)

/-- For any subgroup `P : Subgroup G` and nontrivial `G`-set `X`, the balanced product
`BalancedProduct P G X` is nontrivial. -/
instance instNontrivialSubgroupUntwist [Nontrivial X] : Nontrivial (BalancedProduct P G X) :=
  (subgroupUntwistEquiv P).nontrivial

end SubgroupUntwist

end TauCeti.BalancedProduct
