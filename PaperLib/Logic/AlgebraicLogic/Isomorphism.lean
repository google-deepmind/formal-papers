module

public import PaperLib.Logic.AlgebraicLogic.Algebraizability

/-!
# The Blok–Pigozzi Isomorphism Theorem and Relative Congruence Lattices

This module develops the Blok–Pigozzi Isomorphism Theorem for algebraizable sentential logics over
an arbitrary first-order language `L : FirstOrder.Language.{u, v}`, together with the complete
lattice structure of relative `K`-congruences `relCongruences K A`.

## Main declarations

- `FirstOrder.Language.equivAlgSemantics.idem`, `IsEquivAlgSemantics.equivAlgSemantics_eq`,
  `IsEquationalVariety.equivAlgSemantics_eq`, `IsEquationalVariety.quotient_mem_struct`: closure
  properties of `equivAlgSemantics`, equivalent algebraic semantics, and equational varieties.
- `FirstOrder.Language.Congruence.comapLift`, `Congruence.quotientComapEquiv`,
  `Congruence.equivCongr`, `DeductiveFilter.equivCongr`, `relCongruences.comap`,
  `relCongruences.comapEquivAlg`, `relCongruences.equivCongrenceOfMemVariety`,
  `relCongruences.correspondence`: quotient transfers, pullbacks, variety congruence
  identification, and correspondence for relative congruences.
- `FirstOrder.Language.relCongruences.completeLattice`,
  `instCompleteLatticeRelCongruencesEquivAlg`, `relCongruences.conGen`, `relCongruences.conGenSet`:
  complete lattice structure and relative `K`-congruence generation.
- `FirstOrder.Language.phiCong`, `HasAlgebraizingPair.psiFilter`,
  `HasAlgebraizingPair.filterEquivAlgOrderIso`, `HasAlgebraizingPair.filterOrderIsoOfSubset`,
  `HasAlgebraizingPair.filterOrderIso`, `HasAlgebraizingPair.filterOrderIsoOfVariety`,
  `HasAlgebraizingPair.filterOrderIsoOfMemVariety`, `IsEquivAlgSemantics.filterOrderIso`: the
  Blok–Pigozzi Isomorphism Theorem `Fi_S(A) ≃o Con_K(A)` with complete-lattice preservation, pair
  independence, and naturality.

## References

* Willem J. Blok and Don Pigozzi, *Algebraizable Logics*, Memoirs of the AMS 77(396) (1989).
* Josep Maria Font, *Abstract Algebraic Logic: An Introductory Textbook*, College Publications
  (2016).
* Jonte Deakin and Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025; CC BY 4.0; prior Rocq mechanization:
  https://github.com/ianshil/algbiint).
-/

@[expose] public section

universe u v w w' w₁ w₂

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Equational Closure and Relative Congruence Lattices -/

section RelativeCongruenceLattice

variable {L : Language.{u, v}}

/-- `equivAlgSemantics` is idempotent at any codomain universe `w'`. -/
@[simp] theorem equivAlgSemantics.idem (K : Set (Bundled.{w} L.Structure)) :
    equivAlgSemantics.{u, v, w', w'} (equivAlgSemantics.{u, v, w, w'} K) =
      equivAlgSemantics.{u, v, w, w'} K := by
  refine Set.Subset.antisymm ?_ (subset_equivAlgSemantics _)
  intro A hA Θ e hK
  exact (mem_equivAlgSemantics_iff.mp hA) Θ e fun B hB v hv ↦
    (eqConseq_singleton_iff.mp ((mem_equivAlgSemantics_iff.mp hB) Θ e hK)) v hv

/-- `equivAlgSemantics.{u, v, w', w'} (equivAlgSemantics.{u, v, w, w'} K)` embeds into
`equivAlgSemantics.{u, v, w, w'} K`. -/
theorem equivAlgSemantics.subset_idem (K : Set (Bundled.{w} L.Structure)) :
    equivAlgSemantics.{u, v, w', w'} (equivAlgSemantics.{u, v, w, w'} K) ⊆
      equivAlgSemantics.{u, v, w, w'} K :=
  (equivAlgSemantics.idem K).subset

/-- Any equivalent algebraic semantics `K` in universe `w` satisfies `equivAlgSemantics K = K`. -/
theorem IsEquivAlgSemantics.equivAlgSemantics_eq {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K) :
    equivAlgSemantics.{u, v, w, w} K = K := by
  rcases hK.1 with ⟨τ, Δ, hpair⟩
  exact Set.Subset.antisymm (hK.2 _ ⟨τ, Δ, hpair.equivAlgSemantics⟩) (subset_equivAlgSemantics K)

/-- Any equivalent algebraic semantics `K` contains `equivAlgSemantics K` in universe `w`. -/
theorem IsEquivAlgSemantics.equivAlgSemantics_subset {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K) :
    equivAlgSemantics.{u, v, w, w} K ⊆ K :=
  hK.equivAlgSemantics_eq.subset

/-- Every equational variety `V` in universe `w` satisfies `equivAlgSemantics V = V`. -/
theorem IsEquationalVariety.equivAlgSemantics_eq {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) : equivAlgSemantics.{u, v, w, w} V = V := by
  refine Set.Subset.antisymm ?_ (subset_equivAlgSemantics V)
  rcases isEquationalVariety_iff.mp hV with ⟨E, rfl⟩
  intro A hA; rw [mem_modelsFinEquations_iff]; rintro ⟨n, s₁, s₂⟩ he
  let t₁ : L.Term ℕ := s₁.relabel Fin.val; let t₂ : L.Term ℕ := s₂.relabel Fin.val
  have hV_eq : EqConseq (modelsFinEquations E) ∅ (t₁, t₂) := by
    rw [eqConseq_empty_iff]
    exact fun B hB ↦ ((mem_modelsFinEquations_iff.mp hB) ⟨n, s₁, s₂⟩ he).relabel Fin.val
  have hA_sat : SatisfiesEquation A t₁ t₂ :=
    (eqConseq_empty_iff.mp (hA ∅ (t₁, t₂) hV_eq)) A rfl
  rw [satisfiesEquation_iff] at hA_sat ⊢; intro u
  let v : ℕ → A := fun k ↦ if hk : k < n then u ⟨k, hk⟩ else s₁.realize u
  have hvu : v ∘ Fin.val = u := funext fun i ↦ by simp [v, i.isLt]
  simpa only [t₁, t₂, Term.realize_relabel, hvu] using hA_sat v

/-- Every equational variety `V` contains `equivAlgSemantics V` in universe `w`. -/
theorem IsEquationalVariety.equivAlgSemantics_subset {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) : equivAlgSemantics.{u, v, w, w} V ⊆ V :=
  hV.equivAlgSemantics_eq.subset

/-- Every quotient of a structure in an equational variety `V` remains in `V`. -/
theorem IsEquationalVariety.quotient_mem_struct {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ V) (θ : L.Congruence A) :
    Bundled.of (c := L.Structure) θ.Quotient ∈ V := by
  rcases isEquationalVariety_iff.mp hV with ⟨E, rfl⟩
  rw [mem_modelsFinEquations_iff] at hA ⊢
  exact fun e he ↦ SatisfiesEquation.of_surjective θ.quotMk θ.quotMk_surjective (hA e he)

section QuotientTransfers

variable {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]

/-- Canonical injective homomorphism `(Congruence.comap h θ).Quotient →[L] θ.Quotient` induced
by `h : A →[L] B` without assuming `[L.IsAlgebraic]`. -/
def Congruence.comapLift (h : A →[L] B) (θ : L.Congruence B) :
    (Congruence.comap h θ).Quotient →[L] θ.Quotient :=
  (Congruence.comap h θ).lift (θ.quotMk.comp h) fun _ _ hxy ↦ by
    rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, θ.quotMk_eq_iff]
    exact (Congruence.comap_rel h θ).mp hxy

theorem Congruence.comapLift_def (h : A →[L] B) (θ : L.Congruence B) :
    Congruence.comapLift h θ =
      (Congruence.comap h θ).lift (θ.quotMk.comp h) fun _ _ hxy ↦ by
        rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, θ.quotMk_eq_iff]
        exact (Congruence.comap_rel h θ).mp hxy := rfl

@[simp, grind =] theorem Congruence.comapLift_toQuotient (h : A →[L] B) (θ : L.Congruence B)
    (a : A) :
    Congruence.comapLift h θ ((Congruence.comap h θ).toQuotient a) = θ.toQuotient (h a) := rfl

/-- `Congruence.comapLift h θ` is always injective (even over relational languages). -/
theorem Congruence.comapLift_injective (h : A →[L] B) (θ : L.Congruence B) :
    Function.Injective (Congruence.comapLift h θ) := by
  rw [Congruence.comapLift_def, Congruence.injective_lift_iff]; ext x y
  rw [Congruence.comap_rel, Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, θ.quotMk_eq_iff]

/-- Canonical `L`-isomorphism `(Congruence.comap e.toHom θ).Quotient ≃[L] θ.Quotient` induced by
an `L`-isomorphism `e : A ≃[L] B`. -/
def Congruence.quotientComapEquiv (e : A ≃[L] B) (θ : L.Congruence B) :
    (Congruence.comap e.toHom θ).Quotient ≃[L] θ.Quotient where
  toFun := Congruence.comapLift e.toHom θ
  invFun := θ.lift ((Congruence.comap e.toHom θ).quotMk.comp e.symm.toHom) fun x y hxy ↦ by
    rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, Congruence.quotMk_eq_iff,
      Congruence.comap_rel]
    simpa only [Equiv.coe_toHom, Equiv.apply_symm_apply] using hxy
  left_inv q := by
    induction q using Congruence.induction_on with | h a
    change (Congruence.comap e.toHom θ).toQuotient (e.symm (e a)) =
      (Congruence.comap e.toHom θ).toQuotient a
    rw [e.symm_apply_apply]
  right_inv q := by
    induction q using Congruence.induction_on with | h b
    change θ.toQuotient (e (e.symm b)) = θ.toQuotient b; rw [e.apply_symm_apply]
  map_fun' f q := (Congruence.comapLift e.toHom θ).map_fun' f q
  map_rel' {n} r q := by
    induction q using Congruence.induction_on_fin with | h a
    change Structure.RelMap r (fun i ↦ θ.toQuotient (e (a i))) ↔
      Structure.RelMap r (fun i ↦ (Congruence.comap e.toHom θ).toQuotient (a i))
    rw [Congruence.relMap_toQuotient, Congruence.relMap_toQuotient]
    refine ⟨fun ⟨b, hab, hrb⟩ ↦ ⟨e.symm ∘ b, fun i ↦ ?_, ?_⟩,
      fun ⟨a', haa', hra'⟩ ↦ ⟨e.toHom ∘ a', fun i ↦ haa' i, (e.map_rel r a').mpr hra'⟩⟩
    · rw [Congruence.comap_rel]
      simpa only [Equiv.coe_toHom, Function.comp_apply, Equiv.apply_symm_apply] using hab i
    · rw [← e.map_rel r (e.symm ∘ b)]
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using hrb

@[simp] theorem Congruence.quotientComapEquiv_toQuotient (e : A ≃[L] B) (θ : L.Congruence B)
    (a : A) :
    Congruence.quotientComapEquiv e θ ((Congruence.comap e.toHom θ).toQuotient a) =
      θ.toQuotient (e a) := rfl

@[simp] theorem Congruence.quotientComapEquiv_symm_toQuotient (e : A ≃[L] B) (θ : L.Congruence B)
    (b : B) :
    (Congruence.quotientComapEquiv e θ).symm (θ.toQuotient b) =
      (Congruence.comap e.toHom θ).toQuotient (e.symm b) := rfl

/-- Order isomorphism `L.Congruence A ≃o L.Congruence B` induced by `e : A ≃[L] B`. -/
def Congruence.equivCongr (e : A ≃[L] B) : L.Congruence A ≃o L.Congruence B where
  toFun θ := Congruence.comap e.symm.toHom θ
  invFun η := Congruence.comap e.toHom η
  left_inv θ := Congruence.ext fun _ _ ↦ by simp
  right_inv η := Congruence.ext fun _ _ ↦ by simp
  map_rel_iff' {θ₁ θ₂} :=
    ⟨fun h x y hxy ↦ by
      have h' : (Congruence.comap e.symm.toHom θ₁) (e x) (e y) := by
        simpa only [Congruence.comap_rel, Equiv.coe_toHom, Equiv.symm_apply_apply] using hxy
      have h'' : (Congruence.comap e.symm.toHom θ₂) (e x) (e y) := h h'
      simpa only [Congruence.comap_rel, Equiv.coe_toHom, Equiv.symm_apply_apply] using h'',
    fun h _ _ hxy ↦ h hxy⟩

@[simp] theorem Congruence.equivCongr_apply (e : A ≃[L] B) (θ : L.Congruence A) :
    Congruence.equivCongr e θ = Congruence.comap e.symm.toHom θ := rfl

@[simp] theorem Congruence.equivCongr_symm_apply (e : A ≃[L] B) (η : L.Congruence B) :
    (Congruence.equivCongr e).symm η = Congruence.comap e.toHom η := rfl

/-- Order isomorphism `DeductiveFilter S A ≃o DeductiveFilter S B` induced by `e : A ≃[L] B`. -/
def DeductiveFilter.equivCongr (S : SententialLogic L) (e : A ≃[L] B) :
    DeductiveFilter S A ≃o DeductiveFilter S B where
  toFun F := DeductiveFilter.comap e.symm.toHom F
  invFun G := DeductiveFilter.comap e.toHom G
  left_inv F := DeductiveFilter.ext fun _ ↦ by simp
  right_inv G := DeductiveFilter.ext fun _ ↦ by simp
  map_rel_iff' {F G} :=
    ⟨fun h a ha ↦ by
      have ha' : a ∈ F := ha
      have h' : e a ∈ DeductiveFilter.comap e.symm.toHom F := by
        rw [DeductiveFilter.mem_comap, Equiv.coe_toHom, e.symm_apply_apply]; exact ha'
      have h'' : e a ∈ DeductiveFilter.comap e.symm.toHom G := h h'
      rw [DeductiveFilter.mem_comap, Equiv.coe_toHom, e.symm_apply_apply] at h''
      exact h'',
    fun h _ ha ↦ h ha⟩

@[simp] theorem DeductiveFilter.equivCongr_apply (S : SententialLogic L) (e : A ≃[L] B)
    (F : DeductiveFilter S A) :
    DeductiveFilter.equivCongr S e F = DeductiveFilter.comap e.symm.toHom F := rfl

@[simp] theorem DeductiveFilter.equivCongr_symm_apply (S : SententialLogic L) (e : A ≃[L] B)
    (G : DeductiveFilter S B) :
    (DeductiveFilter.equivCongr S e).symm G = DeductiveFilter.comap e.toHom G := rfl

end QuotientTransfers

section RelCongruenceClosure

/-- `equivAlgSemantics` is closed backwards under congruence pullback along `h : A →[L] B`. -/
theorem relCongruences.comap_mem_equivAlgSemantics {K : Set (Bundled.{w} L.Structure)}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (h : A →[L] B) {θ : L.Congruence B}
    (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈ equivAlgSemantics.{u, v, w, w₂} K) :
    Bundled.of (c := L.Structure) (Congruence.comap h θ).Quotient ∈
      equivAlgSemantics.{u, v, w, w₁} K :=
  equivAlgSemantics.mem_of_injective hθ (Congruence.comapLift h θ)
    (Congruence.comapLift_injective h θ)

/-- The quotient by `⊤ : L.Congruence A` always lies in `equivAlgSemantics K`. -/
theorem relCongruences.top_mem_equivAlgSemantics (K : Set (Bundled.{w} L.Structure))
    (A : Type w') [L.Structure A] :
    Bundled.of (c := L.Structure) (⊤ : L.Congruence A).Quotient ∈
      equivAlgSemantics.{u, v, w, w'} K := by
  have hsub : Subsingleton (⊤ : L.Congruence A).Quotient :=
    ((⊤ : L.Congruence A).subsingleton_quotient_iff).mpr rfl
  intro Θ e _; rw [eqConseq_singleton_iff]; exact fun _ _ ↦ hsub.elim _ _

/-- `equivAlgSemantics` quotients are closed under arbitrary congruence intersections `sInf`. -/
theorem relCongruences.sInf_mem_equivAlgSemantics {K : Set (Bundled.{w} L.Structure)}
    {A : Type w'} [L.Structure A] {S : Set (L.Congruence A)}
    (hS : ∀ θ ∈ S, Bundled.of (c := L.Structure) θ.Quotient ∈
      equivAlgSemantics.{u, v, w, w'} K) :
    Bundled.of (c := L.Structure) (sInf S).Quotient ∈ equivAlgSemantics.{u, v, w, w'} K := by
  let φ : A →[L] ∀ θ : S, θ.val.Quotient := Hom.pi fun θ ↦ θ.val.quotMk
  have hker : sInf S = Congruence.ker φ := by
    ext x y; rw [Congruence.sInf_rel, Congruence.ker_rel, funext_iff]
    refine ⟨fun h θ ↦ ?_, fun h θ hθ ↦ ?_⟩
    · change θ.val.quotMk x =
        θ.val.quotMk y; rw [Congruence.quotMk_eq_iff]; exact h θ.val θ.property
    · have hθ' := h ⟨θ, hθ⟩; change θ.quotMk x = θ.quotMk y at hθ'
      rwa [Congruence.quotMk_eq_iff] at hθ'
  have hpi : Bundled.of (c := L.Structure) (∀ θ : S, θ.val.Quotient) ∈
      equivAlgSemantics.{u, v, w, w'} K :=
    equivAlgSemantics.mem_pi fun (θ : S) ↦ hS θ.val θ.property
  exact equivAlgSemantics.mem_of_injective hpi ((sInf S).lift φ hker.le)
    ((Congruence.injective_lift_iff hker.le).mpr hker)

/-- `equivAlgSemantics` quotients are closed under binary congruence intersection `θ₁ ⊓ θ₂`. -/
theorem relCongruences.inf_mem_equivAlgSemantics {K : Set (Bundled.{w} L.Structure)}
    {A : Type w'} [L.Structure A] {θ₁ θ₂ : L.Congruence A}
    (h₁ : Bundled.of (c := L.Structure) θ₁.Quotient ∈ equivAlgSemantics.{u, v, w, w'} K)
    (h₂ : Bundled.of (c := L.Structure) θ₂.Quotient ∈ equivAlgSemantics.{u, v, w, w'} K) :
    Bundled.of (c := L.Structure) (θ₁ ⊓ θ₂).Quotient ∈ equivAlgSemantics.{u, v, w, w'} K := by
  have hEq : sInf ({θ₁, θ₂} : Set (L.Congruence A)) = θ₁ ⊓ θ₂ := by ext x y; simp
  rw [← hEq]
  exact relCongruences.sInf_mem_equivAlgSemantics <| by rintro θ (rfl | rfl) <;> assumption

/-- Quotient congruences `d / c` preserve `equivAlgSemantics` membership. -/
theorem relCongruences.quotCongruence_mem_equivAlgSemantics {K : Set (Bundled.{w} L.Structure)}
    {A : Type w'} [L.Structure A] {c d : L.Congruence A} (h : c ≤ d)
    (hd : Bundled.of (c := L.Structure) d.Quotient ∈ equivAlgSemantics.{u, v, w, w'} K) :
    Bundled.of (c := L.Structure) (Congruence.quotCongruence h).Quotient ∈
      equivAlgSemantics.{u, v, w, w'} K :=
  equivAlgSemantics.mem_of_equiv hd (Congruence.quotientQuotientEquiv h).symm

/-- Pullback of relative `equivAlgSemantics K`-congruences along `h : A →[L] B` across arbitrary
universes `w₁, w₂`. -/
def relCongruences.comapEquivAlg (K : Set (Bundled.{w} L.Structure))
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] (h : A →[L] B)
    (c : relCongruences (equivAlgSemantics.{u, v, w, w₂} K) B) :
    relCongruences (equivAlgSemantics.{u, v, w, w₁} K) A :=
  ⟨Congruence.comap h c.val, relCongruences.comap_mem_equivAlgSemantics h c.property⟩

theorem relCongruences.comapEquivAlg_def (K : Set (Bundled.{w} L.Structure))
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] (h : A →[L] B)
    (c : relCongruences (equivAlgSemantics.{u, v, w, w₂} K) B) :
    relCongruences.comapEquivAlg K h c =
      ⟨Congruence.comap h c.val, relCongruences.comap_mem_equivAlgSemantics h c.property⟩ := rfl

@[simp] theorem relCongruences.coe_comapEquivAlg (K : Set (Bundled.{w} L.Structure))
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] (h : A →[L] B)
    (c : relCongruences (equivAlgSemantics.{u, v, w, w₂} K) B) :
    ((relCongruences.comapEquivAlg K h c : relCongruences _ A).val : L.Congruence A) =
      Congruence.comap h c.val := rfl

@[grind =] theorem relCongruences.comapEquivAlg_rel (K : Set (Bundled.{w} L.Structure))
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] (h : A →[L] B)
    (c : relCongruences (equivAlgSemantics.{u, v, w, w₂} K) B) {x y : A} :
    (relCongruences.comapEquivAlg K h c).val x y ↔ c.val (h x) (h y) := Iff.rfl

/-- Pullback of relative `K`-congruences along `h : A →[L] B` whenever
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
def relCongruences.comap {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (c : relCongruences K B) : relCongruences K A :=
  ⟨Congruence.comap h c.val,
    hsub (relCongruences.comap_mem_equivAlgSemantics h (subset_equivAlgSemantics K c.property))⟩

theorem relCongruences.comap_def {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (c : relCongruences K B) :
    relCongruences.comap hsub h c =
      ⟨Congruence.comap h c.val,
        hsub (relCongruences.comap_mem_equivAlgSemantics h
            (subset_equivAlgSemantics K c.property))⟩ :=
  rfl

@[simp] theorem relCongruences.coe_comap {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (c : relCongruences K B) :
    ((relCongruences.comap hsub h c : relCongruences K A).val : L.Congruence A) =
      Congruence.comap h c.val := rfl

@[grind =] theorem relCongruences.comap_rel {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (c : relCongruences K B) {x y : A} :
    (relCongruences.comap hsub h c).val x y ↔ c.val (h x) (h y) := Iff.rfl

/-- Pullback of relative `K`-congruences is monotone. -/
theorem relCongruences.comap_mono {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (h : A →[L] B) {c₁ c₂ : relCongruences K B} (hle : c₁ ≤ c₂) :
    relCongruences.comap hsub h c₁ ≤ relCongruences.comap hsub h c₂ := fun _ _ hxy ↦ hle hxy

/-- Order isomorphism between relative `equivAlgSemantics K`-congruences induced by
`e : A ≃[L] B` across universes `w₁, w₂`. -/
def relCongruences.equivCongrEquivAlg (K : Set (Bundled.{w} L.Structure))
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    relCongruences (equivAlgSemantics.{u, v, w, w₁} K) A ≃o
      relCongruences (equivAlgSemantics.{u, v, w, w₂} K) B where
  toFun c := relCongruences.comapEquivAlg K e.symm.toHom c
  invFun d := relCongruences.comapEquivAlg K e.toHom d
  left_inv c := relCongruences_ext fun _ _ ↦ by simp
  right_inv d := relCongruences_ext fun _ _ ↦ by simp
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by
      have h' : (relCongruences.comapEquivAlg K e.symm.toHom c₁).val (e x) (e y) := by
        simpa only [relCongruences.comapEquivAlg_rel, Equiv.coe_toHom,
          Equiv.symm_apply_apply] using hxy
      have h'' : (relCongruences.comapEquivAlg K e.symm.toHom c₂).val (e x) (e y) := h h'
      simpa only [relCongruences.comapEquivAlg_rel, Equiv.coe_toHom,
        Equiv.symm_apply_apply] using h'',
    fun h _ _ hxy ↦ h hxy⟩

/-- Order isomorphism between relative `K`-congruences induced by `e : A ≃[L] B` when
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
def relCongruences.equivCongr {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A B : Type w} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) : relCongruences K A ≃o relCongruences K B where
  toFun c := relCongruences.comap hsub e.symm.toHom c
  invFun d := relCongruences.comap hsub e.toHom d
  left_inv c := relCongruences_ext fun _ _ ↦ by simp
  right_inv d := relCongruences_ext fun _ _ ↦ by simp
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by
      have h' : (relCongruences.comap hsub e.symm.toHom c₁).val (e x) (e y) := by
        simpa only [relCongruences.comap_rel, Equiv.coe_toHom, Equiv.symm_apply_apply] using hxy
      have h'' : (relCongruences.comap hsub e.symm.toHom c₂).val (e x) (e y) := h h'
      simpa only [relCongruences.comap_rel, Equiv.coe_toHom, Equiv.symm_apply_apply] using h'',
    fun h _ _ hxy ↦ h hxy⟩

/-- For an equational variety `V` and a member `A ∈ V`, `relCongruences V A` is order-isomorphic
to `L.Congruence A`. -/
def relCongruences.equivCongrenceOfMemVariety {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ V) : relCongruences V A ≃o L.Congruence A where
  toFun c := c.val
  invFun θ := ⟨θ, hV.quotient_mem_struct hA θ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem relCongruences.equivCongrenceOfMemVariety_apply
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ V) (c : relCongruences V A) :
    relCongruences.equivCongrenceOfMemVariety hV hA c = c.val := rfl

@[simp] theorem relCongruences.equivCongrenceOfMemVariety_symm_apply
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ V) (θ : L.Congruence A) :
    ((relCongruences.equivCongrenceOfMemVariety hV hA).symm θ : relCongruences V A).val = θ := rfl

/-- Relative Fourth Isomorphism (Lattice Correspondence) Theorem: for `c : relCongruences K A`,
`{d : relCongruences K A // c ≤ d} ≃o relCongruences K c.1.Quotient`. -/
def relCongruences.correspondence {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A : Type w} [L.Structure A]
    (c : relCongruences K A) :
    {d : relCongruences K A // c ≤ d} ≃o relCongruences K c.val.Quotient where
  toFun d := ⟨Congruence.quotCongruence d.property,
    hsub (relCongruences.quotCongruence_mem_equivAlgSemantics d.property
      (subset_equivAlgSemantics K d.val.property))⟩
  invFun η :=
    ⟨relCongruences.comap hsub c.val.quotMk η, fun x y hxy ↦ by
      rw [relCongruences.comap_rel, Congruence.quotMk_eq_iff.mpr hxy]; exact η.val.refl _⟩
  left_inv d := Subtype.ext
      (relCongruences_ext fun x y ↦ Congruence.quotCongruence_quotMk d.property x y)
  right_inv η := relCongruences_ext fun q₁ q₂ ↦ by
    induction q₁ using Congruence.induction_on with | h x
    induction q₂ using Congruence.induction_on with | h y
    have hle : c.val ≤ (relCongruences.comap hsub c.val.quotMk η).val := fun a b hab ↦ by
      rw [relCongruences.comap_rel, Congruence.quotMk_eq_iff.mpr hab]; exact η.val.refl _
    change Congruence.quotCongruence hle (c.val.toQuotient x) (c.val.toQuotient y) ↔
      η.val (c.val.toQuotient x) (c.val.toQuotient y)
    rw [Congruence.quotCongruence_toQuotient]; rfl
  map_rel_iff' {d₁ d₂} :=
    ⟨fun h x y hxy ↦
        (Congruence.quotCongruence_quotMk d₂.property x y).mp
          (h ((Congruence.quotCongruence_quotMk d₁.property x y).mpr hxy)),
      fun h q₁ q₂ hq ↦ by
        induction q₁ using Congruence.induction_on with | h x
        induction q₂ using Congruence.induction_on with | h y
        exact (Congruence.quotCongruence_toQuotient d₂.property x y).mpr
          (h ((Congruence.quotCongruence_toQuotient d₁.property x y).mp hq))⟩

end RelCongruenceClosure

section CompleteLatticeInstances

/-- Complete lattice structure on `relCongruences K A` whenever
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
@[instance_reducible]
noncomputable def relCongruences.completeLattice {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) (A : Type w) [L.Structure A] :
    CompleteLattice (relCongruences K A) :=
  let _ : Top (relCongruences K A) := ⟨⟨⊤, hsub (relCongruences.top_mem_equivAlgSemantics K A)⟩⟩
  let _ : Min (relCongruences K A) :=
    ⟨fun c d ↦ ⟨c.val ⊓ d.val, hsub (relCongruences.inf_mem_equivAlgSemantics
      (subset_equivAlgSemantics K c.property) (subset_equivAlgSemantics K d.property))⟩⟩
  let _ : InfSet (relCongruences K A) :=
    ⟨fun S ↦ ⟨sInf (Subtype.val '' S), hsub (relCongruences.sInf_mem_equivAlgSemantics <| by
      rintro _ ⟨c, _, rfl⟩; exact subset_equivAlgSemantics K c.property)⟩⟩
  { __ := completeLatticeOfInf (relCongruences K A) fun _ ↦
      ⟨fun c hc _ _ h ↦ h c.val ⟨c, hc, rfl⟩, fun _ hle _ _ h _ ⟨_, hd, hEq⟩ ↦ hEq ▸ hle hd h⟩
    inf := (· ⊓ ·)
    inf_le_left := fun _ _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h₁ h₂ _ _ h ↦ ⟨h₁ h, h₂ h⟩
    top := ⊤
    le_top := fun _ _ _ _ ↦ trivial }

/-- Complete lattice structure on `relCongruences (equivAlgSemantics.{u, v, w, w'} K) A`. -/
noncomputable instance instCompleteLatticeRelCongruencesEquivAlg
    (K : Set (Bundled.{w} L.Structure)) (A : Type w') [L.Structure A] :
    CompleteLattice (relCongruences (equivAlgSemantics.{u, v, w, w'} K) A) :=
  relCongruences.completeLattice (equivAlgSemantics.subset_idem K) A

/-- Complete lattice structure on `relCongruences K A` for an equivalent algebraic semantics `K`. -/
@[instance_reducible]
noncomputable def IsEquivAlgSemantics.completeLatticeRelCongruences {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    (A : Type w) [L.Structure A] : CompleteLattice (relCongruences K A) :=
  relCongruences.completeLattice hK.equivAlgSemantics_subset A

/-- Complete lattice structure on `relCongruences V A` for any equational variety `V`. -/
@[instance_reducible]
noncomputable def IsEquationalVariety.completeLatticeRelCongruences
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (A : Type w) [L.Structure A] : CompleteLattice (relCongruences V A) :=
  relCongruences.completeLattice hV.equivAlgSemantics_subset A

@[simp] theorem relCongruences.coe_top_of_completeLattice {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) (A : Type w) [L.Structure A] :
    let _ := relCongruences.completeLattice hsub A
    ((⊤ : relCongruences K A).val : L.Congruence A) = ⊤ := rfl

@[simp] theorem relCongruences.coe_inf_of_completeLattice {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A : Type w} [L.Structure A]
    (c d : relCongruences K A) :
    let _ := relCongruences.completeLattice hsub A
    ((c ⊓ d).val : L.Congruence A) = c.val ⊓ d.val := rfl

@[simp] theorem relCongruences.coe_sInf_of_completeLattice {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A : Type w} [L.Structure A]
    (S : Set (relCongruences K A)) :
    let _ := relCongruences.completeLattice hsub A
    ((sInf S).val : L.Congruence A) = sInf (Subtype.val '' S) := rfl

@[simp] theorem relCongruences.coe_iInf_of_completeLattice {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) {A : Type w} [L.Structure A] {ι : Sort*}
    (f : ι → relCongruences K A) :
    let _ := relCongruences.completeLattice hsub A
    ((⨅ i, f i).val : L.Congruence A) = ⨅ i, (f i).val := by
  let _ := relCongruences.completeLattice hsub A
  ext x y; change (sInf (Subtype.val '' Set.range f)) x y ↔ (⨅ i, (f i).val) x y
  rw [Congruence.sInf_rel, Congruence.iInf_rel]
  exact ⟨fun h i ↦ h (f i).val ⟨f i, ⟨i, rfl⟩, rfl⟩, fun h _ ⟨_, ⟨i, hi⟩, hd⟩ ↦ hd ▸ hi ▸ h i⟩

/-- Relative `K`-congruence generation `conGen hsub R` on `A` when
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
noncomputable def relCongruences.conGen {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) (A : Type w) [L.Structure A]
    (R : A → A → Prop) : relCongruences K A :=
  let _ := relCongruences.completeLattice hsub A
  sInf {c : relCongruences K A | ∀ x y, R x y → c.val x y}

theorem relCongruences.conGen_def {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) (A : Type w) [L.Structure A]
    (R : A → A → Prop) :
    relCongruences.conGen hsub A R =
      let _ := relCongruences.completeLattice hsub A
      sInf {c : relCongruences K A | ∀ x y, R x y → c.val x y} := rfl

@[simp, grind =] theorem relCongruences.conGen_le_iff {K : Set (Bundled.{w} L.Structure)}
    {hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K} {A : Type w} [L.Structure A]
    {R : A → A → Prop} {c : relCongruences K A} :
    @LE.le (relCongruences K A) (relCongruences.completeLattice hsub A).toLE
        (relCongruences.conGen hsub A R) c ↔
      ∀ x y, R x y → c.val x y := by
  let _ := relCongruences.completeLattice hsub A
  refine ⟨fun h x y hxy ↦ h ?_, fun hc ↦ sInf_le hc⟩
  change (sInf (Subtype.val '' {d : relCongruences K A | ∀ u v, R u v → d.val u v})) x y
  rw [Congruence.sInf_rel]; rintro _ ⟨d, hd, rfl⟩; exact hd x y hxy

/-- Relative `K`-congruence generation by a set of pairs `R : Set (A × A)` when
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
noncomputable def relCongruences.conGenSet {K : Set (Bundled.{w} L.Structure)}
    (hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K) (A : Type w) [L.Structure A]
    (R : Set (A × A)) : relCongruences K A :=
  relCongruences.conGen hsub A fun x y ↦ (x, y) ∈ R

@[simp, grind =] theorem relCongruences.conGenSet_le_iff {K : Set (Bundled.{w} L.Structure)}
    {hsub : equivAlgSemantics.{u, v, w, w} K ⊆ K} {A : Type w} [L.Structure A]
    {R : Set (A × A)} {c : relCongruences K A} :
    @LE.le (relCongruences K A) (relCongruences.completeLattice hsub A).toLE
        (relCongruences.conGenSet hsub A R) c ↔
      ∀ p ∈ R, c.val p.1 p.2 := by
  change @LE.le (relCongruences K A) (relCongruences.completeLattice hsub A).toLE
    (relCongruences.conGen hsub A fun x y ↦ (x, y) ∈ R) c ↔ _
  rw [relCongruences.conGen_le_iff]
  exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hxy ↦ h (x, y) hxy⟩

/-- Relative congruence generation by `R : Set (A × A)` in
`relCongruences (equivAlgSemantics.{u, v, w, w'} K) A`. -/
noncomputable def relCongruences.conGenSetEquivAlg (K : Set (Bundled.{w} L.Structure))
    (A : Type w') [L.Structure A] (R : Set (A × A)) :
    relCongruences (equivAlgSemantics.{u, v, w, w'} K) A :=
  relCongruences.conGenSet (equivAlgSemantics.subset_idem K) A R

@[simp, grind =] theorem relCongruences.conGenSetEquivAlg_le_iff
    {K : Set (Bundled.{w} L.Structure)} {A : Type w'} [L.Structure A] {R : Set (A × A)}
    {c : relCongruences (equivAlgSemantics.{u, v, w, w'} K) A} :
    relCongruences.conGenSetEquivAlg K A R ≤ c ↔ ∀ p ∈ R, c.val p.1 p.2 :=
  relCongruences.conGenSet_le_iff

end CompleteLatticeInstances

end RelativeCongruenceLattice

/-! ### 2. The Blok–Pigozzi Isomorphism Theorem -/

section BlokPigozziIsomorphism

variable {L : Language.{u, v}}

private lemma realize_pair_vars_eq {A : Type*} [L.Structure A] (δ : L.Term (Fin 2)) (k l : ℕ)
    (v : ℕ → A) {a b : A} (hk : v k = a) (hl : v l = b) :
    (δ.subst (pairSubst (.var k) (.var l))).realize v =
      δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b) := by
  rw [realize_subst_pairSubst, Term.realize_var, Term.realize_var, hk, hl]

private lemma realize_pair_ite_comp {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (δ : L.Term (Fin 2)) (a₁ a₂ : A) :
    h (δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a₁ else a₂)) =
      δ.realize (fun i : Fin 2 ↦ if i.val = 0 then h a₁ else h a₂) := by
  rw [← HomClass.realize_term h]; congr 1; funext i; fin_cases i <;> rfl

/-- The congruence `Φ_A(F)` on `A` induced by a deductive filter `F : DeductiveFilter S A` and
congruence formulas `Δ`: `(a, b) ∈ Φ_A(F)` iff `Δ^A(a, b) ⊆ F`. -/
def phiCong (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) (hΔ : IsCongruenceFormulas S Δ)
    {A : Type w'} [L.Structure A] (F : DeductiveFilter S A) : L.Congruence A where
  toSetoid :=
    { r := fun a b ↦ ∀ δ ∈ Δ, δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b) ∈ F
      iseqv :=
        ⟨fun a δ hδ ↦ by
          have href : S.entails ∅ (δ.subst (pairSubst (.var 0) (.var 0))) :=
            hΔ.refl (.var 0) _ (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)
          have hreal := F.closed href (fun _ ↦ a) fun _ h ↦ False.elim h
          simpa only [realize_subst_pairSubst, Term.realize_var, ite_self] using hreal,
         fun {a b} hab δ hδ ↦ by
          have hsent := hΔ.symm (.var 0) (.var 1) (δ.subst (pairSubst (.var 1) (.var 0)))
            (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)
          let v : ℕ → A := fun n ↦ if n = 0 then a else b
          have hprem : ∀ γ ∈ applyFormTrans Δ (.var 0) (.var 1), γ.realize v ∈ F := by
            rintro _ ⟨δ', hδ', rfl⟩; rw [realize_pair_vars_eq δ' 0 1 v rfl rfl]; exact hab δ' hδ'
          have hreal := F.closed hsent v hprem
          rwa [realize_pair_vars_eq δ 1 0 v rfl rfl] at hreal,
         fun {a b c} hab hbc δ hδ ↦ by
          have hsent := hΔ.trans (.var 0) (.var 1) (.var 2)
            (δ.subst (pairSubst (.var 0) (.var 2))) (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)
          let v : ℕ → A := fun n ↦ if n = 0 then a else if n = 1 then b else c
          have hprem : ∀ γ ∈ applyFormTrans Δ (.var 0) (.var 1) ∪
              applyFormTrans Δ (.var 1) (.var 2), γ.realize v ∈ F := by
            rintro _ (⟨δ', hδ', rfl⟩ | ⟨δ', hδ', rfl⟩)
            · rw [realize_pair_vars_eq δ' 0 1 v rfl rfl]; exact hab δ' hδ'
            · rw [realize_pair_vars_eq δ' 1 2 v rfl rfl]; exact hbc δ' hδ'
          have hreal := F.closed hsent v hprem
          rwa [realize_pair_vars_eq δ 0 2 v rfl rfl] at hreal⟩ }
  fun_equiv' := fun {n} f {x y} h δ hδ ↦ by
    let xs : Fin n → L.Term ℕ := fun i ↦ .var i.val
    let ys : Fin n → L.Term ℕ := fun i ↦ .var (n + i.val)
    have hsent := hΔ.2 f xs ys (δ.subst (pairSubst (.func f xs) (.func f ys)))
      (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)
    let v : ℕ → A := fun k ↦
      if hk : k < n then x ⟨k, hk⟩
      else if hk2 : k - n < n then y ⟨k - n, hk2⟩
      else Structure.funMap f x
    have hvx : ∀ i : Fin n, v i.val = x i := fun i ↦ by simp only [v, i.isLt, ↓reduceDIte, Fin.eta]
    have hvy : ∀ i : Fin n, v (n + i.val) = y i := fun i ↦ by
      have hsub : n + i.val - n = i.val := Nat.add_sub_cancel_left n i.val
      have hlt : n + i.val - n < n := by rw [hsub]; exact i.isLt
      have hnot : ¬ (n + i.val < n) := Nat.not_lt.mpr (Nat.le_add_right n i.val)
      have hfin : (⟨n + i.val - n, hlt⟩ : Fin n) = i := Fin.ext hsub
      simp only [v, hnot, ↓reduceDIte, hlt, hfin]
    have hprem : ∀ γ ∈ ⋃ i : Fin n, applyFormTrans Δ (xs i) (ys i), γ.realize v ∈ F := by
      intro γ hγ; rcases Set.mem_iUnion.mp hγ with ⟨i, hi⟩
      rcases mem_applyFormTrans_iff.mp hi with ⟨δ', hδ', rfl⟩
      rw [realize_subst_pairSubst, Term.realize_var, Term.realize_var, hvx i, hvy i]
      exact h i δ' hδ'
    have hreal := F.closed hsent v hprem
    have hfx : (Term.func f xs).realize v = Structure.funMap f x := by
      simp only [Term.realize_func]; exact congrArg (Structure.funMap f) (funext hvx)
    have hfy : (Term.func f ys).realize v = Structure.funMap f y := by
      simp only [Term.realize_func]; exact congrArg (Structure.funMap f) (funext hvy)
    simpa only [realize_subst_pairSubst, hfx, hfy] using hreal

theorem phiCong_def (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A] (F : DeductiveFilter S A) :
    (phiCong S Δ hΔ F : A → A → Prop) =
      fun a b ↦ ∀ δ ∈ Δ, δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b) ∈ F := rfl

@[simp, grind =] theorem phiCong_rel (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A] (F : DeductiveFilter S A)
    {a b : A} :
    phiCong S Δ hΔ F a b ↔
      ∀ δ ∈ Δ, δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b) ∈ F := Iff.rfl

/-- `phiCong` is monotone in the deductive filter `F`. -/
theorem phiCong_mono (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A] {F G : DeductiveFilter S A}
    (hle : F ≤ G) : phiCong S Δ hΔ F ≤ phiCong S Δ hΔ G := fun _ _ hab δ hδ ↦ hle (hab δ hδ)

/-- `phiCong` does not depend on the choice of congruence formula set `Δ`. -/
theorem phiCong_eq_of_isCongruenceFormulas {S : SententialLogic L}
    {Δ₁ Δ₂ : Set (L.Term (Fin 2))} (h₁ : IsCongruenceFormulas S Δ₁)
    (h₂ : IsCongruenceFormulas S Δ₂) {A : Type w'} [L.Structure A] (F : DeductiveFilter S A) :
    phiCong S Δ₁ h₁ F = phiCong S Δ₂ h₂ F := by
  have hinter := h₁.interderivable h₂ (.var 0) (.var 1)
  ext a b; let v : ℕ → A := fun n ↦ if n = 0 then a else b
  have hdir : ∀ {E₁ E₂ : Set (L.Term (Fin 2))} (hE₁ : IsCongruenceFormulas S E₁)
      (hE₂ : IsCongruenceFormulas S E₂),
      S.EntailsSet (applyFormTrans E₁ (.var 0) (.var 1)) (applyFormTrans E₂ (.var 0) (.var 1)) →
      phiCong S E₁ hE₁ F a b → phiCong S E₂ hE₂ F a b := by
    intro E₁ E₂ hE₁ hE₂ hEnt hab δ hδ
    have hprem : ∀ γ ∈ applyFormTrans E₁ (.var 0) (.var 1), γ.realize v ∈ F := by
      rintro _ ⟨δ', hδ', rfl⟩
      rw [realize_pair_vars_eq δ' 0 1 v rfl rfl]; exact (phiCong_rel S E₁ hE₁ F).mp hab δ' hδ'
    have hreal := F.closed (hEnt _ (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)) v hprem
    rwa [realize_pair_vars_eq δ 0 1 v rfl rfl] at hreal
  exact ⟨hdir h₁ h₂ hinter.1, hdir h₂ h₁ hinter.2⟩

/-- Naturality of `phiCong` along any `L`-homomorphism `h : A →[L] B`. -/
theorem phiCong_comap (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (h : A →[L] B) (F : DeductiveFilter S B) :
    phiCong S Δ hΔ (DeductiveFilter.comap h F) = Congruence.comap h (phiCong S Δ hΔ F) := by
  ext a₁ a₂
  simp only [phiCong_rel, DeductiveFilter.mem_comap, Congruence.comap_rel, realize_pair_ite_comp]

@[simp] theorem phiCong_top (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) (A : Type w') [L.Structure A] :
    phiCong S Δ hΔ (⊤ : DeductiveFilter S A) = ⊤ := by ext; simp

@[simp] theorem phiCong_inf (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A] (F G : DeductiveFilter S A) :
    phiCong S Δ hΔ (F ⊓ G) = phiCong S Δ hΔ F ⊓ phiCong S Δ hΔ G := by
  ext; simp only [phiCong_rel, DeductiveFilter.mem_inf, Congruence.inf_rel]
  exact ⟨fun h ↦ ⟨fun δ hδ ↦ (h δ hδ).1, fun δ hδ ↦ (h δ hδ).2⟩,
    fun ⟨h₁, h₂⟩ δ hδ ↦ ⟨h₁ δ hδ, h₂ δ hδ⟩⟩

theorem phiCong_sInf (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A]
    (𝓕 : Set (DeductiveFilter S A)) :
    phiCong S Δ hΔ (sInf 𝓕) = ⨅ F ∈ 𝓕, phiCong S Δ hΔ F := by
  ext; simp only [phiCong_rel, DeductiveFilter.mem_sInf, Congruence.iInf_rel]
  exact ⟨fun h F hF δ hδ ↦ h δ hδ F hF, fun h δ hδ F hF ↦ h F hF δ hδ⟩

theorem phiCong_iInf (S : SententialLogic L) (Δ : Set (L.Term (Fin 2)))
    (hΔ : IsCongruenceFormulas S Δ) {A : Type w'} [L.Structure A] {ι : Sort*}
    (F : ι → DeductiveFilter S A) :
    phiCong S Δ hΔ (⨅ i, F i) = ⨅ i, phiCong S Δ hΔ (F i) := by
  ext; simp only [phiCong_rel, DeductiveFilter.mem_iInf, Congruence.iInf_rel]
  exact ⟨fun h i δ hδ ↦ h δ hδ i, fun h δ hδ i ↦ h i δ hδ⟩

namespace HasAlgebraizingPair

variable {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}

/-- The quotient `A / Φ_A(F)` always belongs to `equivAlgSemantics K` in universe `w'`. -/
theorem phiCong_mem_equivAlgSemantics (h : HasAlgebraizingPair S K τ Δ)
    {A : Type w'} [L.Structure A] (F : DeductiveFilter S A) :
    Bundled.of (c := L.Structure) (phiCong S Δ h.isCongruenceFormulas F).Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K := by
  classical
  let θ := phiCong S Δ h.isCongruenceFormulas F
  intro Θ e hK; rw [eqConseq_singleton_iff]; intro vbar hvbar
  choose v hv using fun n ↦ θ.quotMk_surjective (vbar n)
  have hvcomp : θ.quotMk ∘ v = vbar := funext hv
  have hsent : S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2) :=
    (h.alg2 Θ e).mp hK
  have hprem : ∀ γ ∈ applyFormTransSet Δ Θ, γ.realize v ∈ F := by
    intro γ hγ; rcases mem_applyFormTransSet_iff.mp hγ with ⟨p, hp, hγp⟩
    rcases mem_applyFormTrans_iff.mp hγp with ⟨δ, hδ, rfl⟩
    have hpbar := hvbar p hp
    rw [← hvcomp, θ.realize_term_quotMk, θ.realize_term_quotMk, θ.quotMk_eq_iff, phiCong_rel]
      at hpbar
    rw [realize_subst_pairSubst]; exact hpbar δ hδ
  rw [← hvcomp, θ.realize_term_quotMk, θ.realize_term_quotMk, θ.quotMk_eq_iff, phiCong_rel]
  intro δ hδ
  have hreal := F.closed (hsent _ (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)) v hprem
  rwa [realize_subst_pairSubst] at hreal

/-- When `equivAlgSemantics.{u, v, w, w} K ⊆ K`, the quotient `A / Φ_A(F)` belongs to `K`. -/
theorem phiCong_mem (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {A : Type w} [L.Structure A] (F : DeductiveFilter S A) :
    Bundled.of (c := L.Structure) (phiCong S Δ h.isCongruenceFormulas F).Quotient ∈ K :=
  hsub (h.phiCong_mem_equivAlgSemantics F)

/-- The deductive filter `Ψ_A(θ)` on `A` induced by a relative congruence `θ` whose quotient lies
in `equivAlgSemantics K`: `a ∈ Ψ_A(θ)` iff `(ε^A(a), δ^A(a)) ∈ θ` for all `(ε, δ) ∈ τ`. -/
def psiFilter (h : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A]
    (θ : L.Congruence A) (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) :
    DeductiveFilter S A where
  carrier := {a : A | ∀ e ∈ τ, θ (e.1.realize (fun _ ↦ a)) (e.2.realize (fun _ ↦ a))}
  closed' {Γ φ} hΓφ v hv := by
    have hK := (h.alg1 Γ φ).mp hΓφ; let vbar : ℕ → θ.Quotient := θ.quotMk ∘ v
    have hvbar : ∀ p ∈ applyEqTransSet τ Γ, p.1.realize vbar = p.2.realize vbar := by
      intro p hp; rcases mem_applyEqTransSet_iff.mp hp with ⟨γ, hγ, hpγ⟩
      rcases mem_applyEqTrans_iff.mp hpγ with ⟨e, he, rfl⟩
      rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst]
      have heq : (fun _ : Fin 1 ↦ γ.realize vbar) = θ.quotMk ∘ (fun _ ↦ γ.realize v) :=
        funext fun _ ↦ θ.realize_term_quotMk γ v
      rw [heq, θ.realize_term_quotMk, θ.realize_term_quotMk, θ.quotMk_eq_iff]
      exact hv γ hγ e he
    intro e he
    have hEq := (mem_equivAlgSemantics_iff.mp hθ) (applyEqTransSet τ Γ) (substEq1 e φ)
      (hK _ (mem_applyEqTrans_iff.mpr ⟨e, he, rfl⟩))
    have hres := (eqConseq_singleton_iff.mp hEq) vbar hvbar
    rw [substEq1_fst, substEq1_snd, Term.realize_subst, Term.realize_subst] at hres
    have heq : (fun _ : Fin 1 ↦ φ.realize vbar) = θ.quotMk ∘ (fun _ ↦ φ.realize v) :=
      funext fun _ ↦ θ.realize_term_quotMk φ v
    rwa [heq, θ.realize_term_quotMk, θ.realize_term_quotMk, θ.quotMk_eq_iff] at hres

theorem psiFilter_def (h : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A]
    (θ : L.Congruence A) (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) :
    ((h.psiFilter θ hθ : DeductiveFilter S A) : Set A) =
      {a : A | ∀ e ∈ τ, θ (e.1.realize (fun _ ↦ a)) (e.2.realize (fun _ ↦ a))} := rfl

@[simp, grind =] theorem mem_psiFilter_iff (h : HasAlgebraizingPair S K τ Δ)
    {A : Type w'} [L.Structure A] {θ : L.Congruence A}
    {hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K} {a : A} :
    a ∈ h.psiFilter θ hθ ↔ ∀ e ∈ τ, θ (e.1.realize (fun _ ↦ a)) (e.2.realize (fun _ ↦ a)) :=
  Iff.rfl

/-- `psiFilter` is monotone in the congruence `θ`. -/
theorem psiFilter_mono (h : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A]
    {θ₁ θ₂ : L.Congruence A}
    {h₁ : Bundled.of (c := L.Structure) θ₁.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K}
    {h₂ : Bundled.of (c := L.Structure) θ₂.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K}
    (hle : θ₁ ≤ θ₂) : h.psiFilter θ₁ h₁ ≤ h.psiFilter θ₂ h₂ := fun _ ha e he ↦ hle (ha e he)

/-- Naturality of `psiFilter` along any `L`-homomorphism `f : A →[L] B`. -/
theorem psiFilter_comap (h : HasAlgebraizingPair S K τ Δ) {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) {θ : L.Congruence B}
    (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w₂} K) :
    h.psiFilter (Congruence.comap f θ) (relCongruences.comap_mem_equivAlgSemantics f hθ) =
      DeductiveFilter.comap f (h.psiFilter θ hθ) := by
  ext a
  simp only [mem_psiFilter_iff, DeductiveFilter.mem_comap, Congruence.comap_rel]
  refine forall₂_congr fun e _ ↦ ?_
  rw [← HomClass.realize_term f, ← HomClass.realize_term f]; rfl

/-- Left inverse identity `Ψ_A(Φ_A(F)) = F`. -/
theorem psiFilter_phiCong (h : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A]
    (F : DeductiveFilter S A) :
    h.psiFilter (phiCong S Δ h.isCongruenceFormulas F) (h.phiCong_mem_equivAlgSemantics F) = F := by
  ext a; have halg3 := h.alg3 (.var 0); let v : ℕ → A := fun _ ↦ a
  rw [mem_psiFilter_iff]; refine ⟨fun ha ↦ ?_, fun ha e he δ hδ ↦ ?_⟩
  · have hprem : ∀ γ ∈ applyFormTransSet Δ (applyEqTrans τ (.var 0)), γ.realize v ∈ F := by
      intro γ hγ; rcases mem_applyFormTransSet_iff.mp hγ with ⟨p, hp, hγp⟩
      rcases mem_applyEqTrans_iff.mp hp with ⟨e, he, rfl⟩
      rcases mem_applyFormTrans_iff.mp hγp with ⟨δ, hδ, rfl⟩
      rw [realize_subst_pairSubst, substEq1_fst, substEq1_snd, Term.realize_subst,
        Term.realize_subst]
      exact (phiCong_rel S Δ h.isCongruenceFormulas F).mp (ha e he) δ hδ
    have hreal := F.closed (halg3.2 (.var 0) (Set.mem_singleton _)) v hprem
    simpa only [v, Term.realize_var] using hreal
  · have hmem : δ.subst (pairSubst (e.1.subst (fun _ ↦ .var 0)) (e.2.subst (fun _ ↦ .var 0))) ∈
        applyFormTransSet Δ (applyEqTrans τ (.var 0)) :=
      mem_applyFormTransSet_iff.mpr ⟨substEq1 e (.var 0),
        mem_applyEqTrans_iff.mpr ⟨e, he, rfl⟩, mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩⟩
    have hreal := F.closed (halg3.1 _ hmem) v fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]; exact ha
    rwa [realize_subst_pairSubst, Term.realize_subst, Term.realize_subst] at hreal

/-- Right inverse identity `Φ_A(Ψ_A(θ)) = θ`. -/
theorem phiCong_psiFilter (h : HasAlgebraizingPair S K τ Δ) {A : Type w'} [L.Structure A]
    {θ : L.Congruence A} (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) :
    phiCong S Δ h.isCongruenceFormulas (h.psiFilter θ hθ) = θ := by
  ext a b; have halg4 := h.alg4 (.var 0, .var 1)
  let v : ℕ → A := fun n ↦ if n = 0 then a else b
  let vbar : ℕ → θ.Quotient := θ.quotMk ∘ v
  have hvbar0 : (Term.var 0 : L.Term ℕ).realize vbar = θ.quotMk a := rfl
  have hvbar1 : (Term.var 1 : L.Term ℕ).realize vbar = θ.quotMk b := rfl
  have hrealδ : ∀ δ : L.Term (Fin 2), (δ.subst (pairSubst (.var 0) (.var 1))).realize vbar =
      θ.quotMk (δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b)) := fun δ ↦ by
    rw [θ.realize_term_quotMk, realize_pair_vars_eq δ 0 1 v rfl rfl]; rfl
  have heqTerm : ∀ (e : L.Term (Fin 1) × L.Term (Fin 1)) (δ : L.Term (Fin 2)),
      ((substEq1 e (δ.subst (pairSubst (.var 0) (.var 1)))).1.realize vbar =
        (substEq1 e (δ.subst (pairSubst (.var 0) (.var 1)))).2.realize vbar) ↔
      θ (e.1.realize (fun _ ↦ δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b)))
        (e.2.realize (fun _ ↦ δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b))) :=
    fun e δ ↦ by
      rw [substEq1_fst, substEq1_snd, Term.realize_subst]
      have hsub : ∀ t : L.Term (Fin 1),
          Term.realize (fun _ : Fin 1 ↦ Term.realize vbar (δ.subst (pairSubst (.var 0) (.var 1))))
            t =
          θ.quotMk (t.realize (fun _ ↦ δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b))) :=
        fun t ↦ by
          have hfn : (fun _ : Fin 1 ↦ Term.realize vbar (δ.subst (pairSubst (.var 0) (.var 1)))) =
              θ.quotMk ∘ (fun _ ↦ δ.realize (fun i : Fin 2 ↦ if i.val = 0 then a else b)) :=
            funext fun _ ↦ hrealδ δ
          rw [hfn, θ.realize_term_quotMk]
      rw [hsub e.1, Term.realize_subst, hsub e.2, θ.quotMk_eq_iff]
  have hequiv : phiCong S Δ h.isCongruenceFormulas (h.psiFilter θ hθ) a b ↔
      ∀ p ∈ applyEqTransSet τ (applyFormTrans Δ (.var 0) (.var 1)),
        p.1.realize vbar = p.2.realize vbar := by
    simp only [phiCong_rel, mem_psiFilter_iff, mem_applyEqTransSet_iff, mem_applyFormTrans_iff]
    exact ⟨by rintro hab p ⟨_, ⟨δ, hδ, rfl⟩, ⟨e, he, rfl⟩⟩; exact (heqTerm e δ).mpr (hab δ hδ e he),
      fun hp δ hδ e he ↦ (heqTerm e δ).mp (hp _ ⟨_, ⟨δ, hδ, rfl⟩, ⟨e, he, rfl⟩⟩)⟩
  rw [hequiv]; refine ⟨fun hp ↦ ?_, fun hab p hp ↦ ?_⟩
  · have hEq := (mem_equivAlgSemantics_iff.mp hθ)
      (applyEqTransSet τ (applyFormTrans Δ (.var 0) (.var 1))) (.var 0, .var 1)
      (halg4.2 (.var 0, .var 1) (Set.mem_singleton _))
    have h01 := (eqConseq_singleton_iff.mp hEq) vbar hp
    rwa [hvbar0, hvbar1, θ.quotMk_eq_iff] at h01
  · have hEq := (mem_equivAlgSemantics_iff.mp hθ) {(.var 0, .var 1)} p (halg4.1 p hp)
    refine (eqConseq_singleton_iff.mp hEq) vbar fun q hq ↦ ?_
    rw [Set.mem_singleton_iff.mp hq, hvbar0, hvbar1, θ.quotMk_eq_iff]; exact hab

/-- Order equivalence `Φ_A(F) ≤ θ ↔ F ≤ Ψ_A(θ)`. -/
theorem phiCong_le_iff_le_psiFilter (h : HasAlgebraizingPair S K τ Δ) {A : Type w'}
    [L.Structure A] {F : DeductiveFilter S A} {θ : L.Congruence A}
    (hθ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) :
    phiCong S Δ h.isCongruenceFormulas F ≤ θ ↔ F ≤ h.psiFilter θ hθ :=
  ⟨fun hle ↦ (h.psiFilter_phiCong F) ▸ h.psiFilter_mono hle,
    fun hle ↦ (h.phiCong_psiFilter hθ) ▸ phiCong_mono S Δ h.isCongruenceFormulas hle⟩

/-- **Blok–Pigozzi Isomorphism Theorem** into `equivAlgSemantics.{u, v, w, w'} K` for any
algebraizing pair `(τ, Δ)` and any `L`-structure `A : Type w'`. -/
def filterEquivAlgOrderIso (h : HasAlgebraizingPair S K τ Δ) (A : Type w') [L.Structure A] :
    DeductiveFilter S A ≃o
      relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) A where
  toFun F := ⟨phiCong S Δ h.isCongruenceFormulas F, h.phiCong_mem_equivAlgSemantics F⟩
  invFun c := h.psiFilter c.val c.property
  left_inv F := h.psiFilter_phiCong F
  right_inv c := Subtype.ext (h.phiCong_psiFilter c.property)
  map_rel_iff' {_ G} :=
    ⟨fun hle ↦ (h.phiCong_le_iff_le_psiFilter (h.phiCong_mem_equivAlgSemantics G)).mp hle |>.trans
        (le_of_eq (h.psiFilter_phiCong G)),
      fun hle ↦ phiCong_mono S Δ h.isCongruenceFormulas hle⟩

@[simp] theorem filterEquivAlgOrderIso_apply_coe (h : HasAlgebraizingPair S K τ Δ)
    (A : Type w') [L.Structure A] (F : DeductiveFilter S A) :
    ((h.filterEquivAlgOrderIso A F :
        relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) A).val :
          L.Congruence A) =
      phiCong S Δ h.isCongruenceFormulas F := rfl

@[simp] theorem filterEquivAlgOrderIso_symm_apply (h : HasAlgebraizingPair S K τ Δ)
    (A : Type w') [L.Structure A]
    (c : relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) A) :
    (h.filterEquivAlgOrderIso A).symm c = h.psiFilter c.val c.property := rfl

/-- Complete-lattice homomorphism `DeductiveFilter S A → CompleteLatticeHom` into
`relCongruences (equivAlgSemantics K) A`. -/
noncomputable def filterEquivAlgCompleteLatticeHom (h : HasAlgebraizingPair S K τ Δ)
    (A : Type w') [L.Structure A] :
    CompleteLatticeHom (DeductiveFilter S A)
      (relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w'} K) A) :=
  OrderIso.toCompleteLatticeHom (h.filterEquivAlgOrderIso A)

/-- Naturality of `filterEquivAlgOrderIso` on `DeductiveFilter.comap` across universes. -/
theorem filterEquivAlgOrderIso_comap (h : HasAlgebraizingPair S K τ Δ) {A : Type w₁}
    {B : Type w₂} [L.Structure A] [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    h.filterEquivAlgOrderIso A (DeductiveFilter.comap f F) =
      relCongruences.comapEquivAlg K f (h.filterEquivAlgOrderIso B F) :=
  Subtype.ext (phiCong_comap S Δ h.isCongruenceFormulas f F)

/-- Naturality of `(filterEquivAlgOrderIso).symm` on `relCongruences.comapEquivAlg`. -/
theorem filterEquivAlgOrderIso_symm_comap (h : HasAlgebraizingPair S K τ Δ) {A : Type w₁}
    {B : Type w₂} [L.Structure A] [L.Structure B] (f : A →[L] B)
    (c : relCongruences (_root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w₂} K) B) :
    (h.filterEquivAlgOrderIso A).symm (relCongruences.comapEquivAlg K f c) =
      DeductiveFilter.comap f ((h.filterEquivAlgOrderIso B).symm c) :=
  h.psiFilter_comap f c.property

/-- **Blok–Pigozzi Isomorphism Theorem** for any class `K` in universe `w` satisfying
`equivAlgSemantics.{u, v, w, w} K ⊆ K`. -/
def filterOrderIsoOfSubset (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    (A : Type w) [L.Structure A] : DeductiveFilter S A ≃o relCongruences K A where
  toFun F := ⟨phiCong S Δ h.isCongruenceFormulas F, h.phiCong_mem hsub F⟩
  invFun c := h.psiFilter c.val (subset_equivAlgSemantics K c.property)
  left_inv F := h.psiFilter_phiCong F
  right_inv c := Subtype.ext (h.phiCong_psiFilter (subset_equivAlgSemantics K c.property))
  map_rel_iff' {_ G} :=
    ⟨fun hle ↦ (h.phiCong_le_iff_le_psiFilter (h.phiCong_mem_equivAlgSemantics G)).mp hle |>.trans
        (le_of_eq (h.psiFilter_phiCong G)),
      fun hle ↦ phiCong_mono S Δ h.isCongruenceFormulas hle⟩

@[simp] theorem filterOrderIsoOfSubset_apply_coe (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    (A : Type w) [L.Structure A] (F : DeductiveFilter S A) :
    ((h.filterOrderIsoOfSubset hsub A F : relCongruences K A).val : L.Congruence A) =
      phiCong S Δ h.isCongruenceFormulas F := rfl

@[simp] theorem filterOrderIsoOfSubset_symm_apply (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    (A : Type w) [L.Structure A] (c : relCongruences K A) :
    (h.filterOrderIsoOfSubset hsub A).symm c =
      h.psiFilter c.val (subset_equivAlgSemantics K c.property) := rfl

/-- Naturality of `filterOrderIsoOfSubset` along any `L`-homomorphism `f : A →[L] B`. -/
theorem filterOrderIsoOfSubset_comap (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {A B : Type w} [L.Structure A] [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    h.filterOrderIsoOfSubset hsub A (DeductiveFilter.comap f F) =
      relCongruences.comap hsub f (h.filterOrderIsoOfSubset hsub B F) :=
  Subtype.ext (phiCong_comap S Δ h.isCongruenceFormulas f F)

/-- Naturality of `(filterOrderIsoOfSubset).symm` along any `L`-homomorphism `f : A →[L] B`. -/
theorem filterOrderIsoOfSubset_symm_comap (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {A B : Type w} [L.Structure A] [L.Structure B] (f : A →[L] B) (c : relCongruences K B) :
    (h.filterOrderIsoOfSubset hsub A).symm (relCongruences.comap hsub f c) =
      DeductiveFilter.comap f ((h.filterOrderIsoOfSubset hsub B).symm c) :=
  h.psiFilter_comap f (subset_equivAlgSemantics K c.property)

/-- `filterOrderIsoOfSubset` preserves arbitrary meets `sInf` into
`relCongruences.completeLattice`. -/
theorem filterOrderIsoOfSubset_map_sInf (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {A : Type w} [L.Structure A] (𝓕 : Set (DeductiveFilter S A)) :
    let _ := relCongruences.completeLattice hsub A
    h.filterOrderIsoOfSubset hsub A (sInf 𝓕) = ⨅ F ∈ 𝓕, h.filterOrderIsoOfSubset hsub A F := by
  let _ := relCongruences.completeLattice hsub A
  exact (h.filterOrderIsoOfSubset hsub A).map_sInf 𝓕

/-- `filterOrderIsoOfSubset` preserves arbitrary joins `sSup` into
`relCongruences.completeLattice`. -/
theorem filterOrderIsoOfSubset_map_sSup (h : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, w} K ⊆ K)
    {A : Type w} [L.Structure A] (𝓕 : Set (DeductiveFilter S A)) :
    let _ := relCongruences.completeLattice hsub A
    h.filterOrderIsoOfSubset hsub A (sSup 𝓕) = ⨆ F ∈ 𝓕, h.filterOrderIsoOfSubset hsub A F := by
  let _ := relCongruences.completeLattice hsub A
  exact (h.filterOrderIsoOfSubset hsub A).map_sSup 𝓕

/-- **Blok–Pigozzi Isomorphism Theorem** for `(τ, Δ)` over an equivalent algebraic semantics `K`:
`DeductiveFilter S A ≃o relCongruences K A`. -/
def filterOrderIso (h : HasAlgebraizingPair S K τ Δ) (hK : IsEquivAlgSemantics S K)
    (A : Type w) [L.Structure A] : DeductiveFilter S A ≃o relCongruences K A :=
  h.filterOrderIsoOfSubset hK.equivAlgSemantics_subset A

@[simp] theorem filterOrderIso_apply_coe (h : HasAlgebraizingPair S K τ Δ)
    (hK : IsEquivAlgSemantics S K) (A : Type w) [L.Structure A] (F : DeductiveFilter S A) :
    ((h.filterOrderIso hK A F : relCongruences K A).val : L.Congruence A) =
      phiCong S Δ h.isCongruenceFormulas F := rfl

@[simp] theorem filterOrderIso_symm_apply (h : HasAlgebraizingPair S K τ Δ)
    (hK : IsEquivAlgSemantics S K) (A : Type w) [L.Structure A] (c : relCongruences K A) :
    (h.filterOrderIso hK A).symm c =
        h.psiFilter c.val (subset_equivAlgSemantics K c.property) := rfl

/-- **Blok–Pigozzi Isomorphism Theorem** over an algebraizing equational variety `K`:
`DeductiveFilter S A ≃o relCongruences K A`. -/
def filterOrderIsoOfVariety (h : HasAlgebraizingPair S K τ Δ) (hV : IsEquationalVariety K)
    (A : Type w) [L.Structure A] : DeductiveFilter S A ≃o relCongruences K A :=
  h.filterOrderIsoOfSubset hV.equivAlgSemantics_subset A

/-- **Blok–Pigozzi Isomorphism Theorem** on a member `A ∈ K` of an algebraizing equational variety
`K`: `DeductiveFilter S A ≃o L.Congruence A`. -/
def filterOrderIsoOfMemVariety (h : HasAlgebraizingPair S K τ Δ) (hV : IsEquationalVariety K)
    {A : Type w} [L.Structure A] (hA : Bundled.of (c := L.Structure) A ∈ K) :
    DeductiveFilter S A ≃o L.Congruence A :=
  (h.filterOrderIsoOfVariety hV A).trans (relCongruences.equivCongrenceOfMemVariety hV hA)

@[simp] theorem filterOrderIsoOfMemVariety_apply (h : HasAlgebraizingPair S K τ Δ)
    (hV : IsEquationalVariety K) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ K) (F : DeductiveFilter S A) :
    h.filterOrderIsoOfMemVariety hV hA F = phiCong S Δ h.isCongruenceFormulas F := rfl

@[simp] theorem filterOrderIsoOfMemVariety_symm_apply (h : HasAlgebraizingPair S K τ Δ)
    (hV : IsEquationalVariety K) {A : Type w} [L.Structure A]
    (hA : Bundled.of (c := L.Structure) A ∈ K) (θ : L.Congruence A) :
    (h.filterOrderIsoOfMemVariety hV hA).symm θ =
      h.psiFilter θ (subset_equivAlgSemantics K (hV.quotient_mem_struct hA θ)) := rfl

end HasAlgebraizingPair

/-- `psiFilter` does not depend on the choice of algebraizing pair `(τ, Δ)`. -/
theorem HasAlgebraizingPair.psiFilter_eq_of_hasAlgebraizingPair {S : SententialLogic L}
    {K₁ : Set (Bundled.{w₁} L.Structure)} {K₂ : Set (Bundled.{w₂} L.Structure)}
    {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : HasAlgebraizingPair S K₁ τ₁ Δ₁) (h₂ : HasAlgebraizingPair S K₂ τ₂ Δ₂)
    {A : Type w'} [L.Structure A] {θ : L.Congruence A}
    (hθ₁ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w₁, w'} K₁)
    (hθ₂ : Bundled.of (c := L.Structure) θ.Quotient ∈
      _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w₂, w'} K₂) :
    h₁.psiFilter θ hθ₁ = h₂.psiFilter θ hθ₂ := by
  let F₂ := h₂.psiFilter θ hθ₂
  have hphi : phiCong S Δ₁ h₁.isCongruenceFormulas F₂ = θ :=
    (phiCong_eq_of_isCongruenceFormulas h₁.isCongruenceFormulas h₂.isCongruenceFormulas F₂).trans
      (h₂.phiCong_psiFilter hθ₂)
  have heq : h₁.psiFilter (phiCong S Δ₁ h₁.isCongruenceFormulas F₂)
      (h₁.phiCong_mem_equivAlgSemantics F₂) = h₁.psiFilter θ hθ₁ := by congr 1
  exact heq.symm.trans (h₁.psiFilter_phiCong F₂)

/-- **Blok–Pigozzi Isomorphism Theorem** directly from `IsEquivAlgSemantics S K`:
`DeductiveFilter S A ≃o relCongruences K A`, independent of the choice of `(τ, Δ)`. -/
noncomputable def IsEquivAlgSemantics.filterOrderIso {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    (A : Type w) [L.Structure A] : DeductiveFilter S A ≃o relCongruences K A :=
  hK.1.choose_spec.choose_spec.filterOrderIso hK A

theorem IsEquivAlgSemantics.filterOrderIso_apply_eq_phiCong {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (h : HasAlgebraizingPair S K τ Δ) (A : Type w) [L.Structure A] (F : DeductiveFilter S A) :
    (hK.filterOrderIso A F).val = phiCong S Δ h.isCongruenceFormulas F :=
  phiCong_eq_of_isCongruenceFormulas hK.1.choose_spec.choose_spec.isCongruenceFormulas
    h.isCongruenceFormulas F

theorem IsEquivAlgSemantics.filterOrderIso_symm_apply_eq_psiFilter {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (h : HasAlgebraizingPair S K τ Δ) {A : Type w} [L.Structure A] (c : relCongruences K A) :
    (hK.filterOrderIso A).symm c = h.psiFilter c.val (subset_equivAlgSemantics K c.property) :=
  HasAlgebraizingPair.psiFilter_eq_of_hasAlgebraizingPair hK.1.choose_spec.choose_spec h
    (subset_equivAlgSemantics K c.property) (subset_equivAlgSemantics K c.property)

/-- Naturality of `IsEquivAlgSemantics.filterOrderIso` on `DeductiveFilter.comap`. -/
theorem IsEquivAlgSemantics.filterOrderIso_comap {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    {A B : Type w} [L.Structure A] [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    hK.filterOrderIso A (DeductiveFilter.comap f F) =
      relCongruences.comap hK.equivAlgSemantics_subset f (hK.filterOrderIso B F) :=
  hK.1.choose_spec.choose_spec.filterOrderIsoOfSubset_comap hK.equivAlgSemantics_subset f F

/-- Naturality of `(IsEquivAlgSemantics.filterOrderIso).symm` on `relCongruences.comap`. -/
theorem IsEquivAlgSemantics.filterOrderIso_symm_comap {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    {A B : Type w} [L.Structure A] [L.Structure B] (f : A →[L] B) (c : relCongruences K B) :
    (hK.filterOrderIso A).symm (relCongruences.comap hK.equivAlgSemantics_subset f c) =
      DeductiveFilter.comap f ((hK.filterOrderIso B).symm c) :=
  hK.1.choose_spec.choose_spec.filterOrderIsoOfSubset_symm_comap hK.equivAlgSemantics_subset f c

end BlokPigozziIsomorphism

end FirstOrder.Language
