module

public import PaperLib.Logic.NonClassical.NelsonLattice
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Heyting.Regular

/-!
# Boolean Filters, Nelson Twist-Structures, and Odintsov's Subalgebra Theorem

Dense and Boolean filters of Heyting algebras (`Order.denseFilter`, `Order.IsBooleanFilter`,
`Order.BooleanFilter`), the Heyting quotient characterization of Boolean filters
(`Order.heytingFilterSetoid`, `Order.isBooleanFilter_iff_quotient_isBoolean`), Nelson
twist-structures $R(H, F)$ (`Order.NelsonTwist`) with their `Order.NelsonLattice` structure and
coordinate API, functoriality in $F$ and $H$, the Sendlewski–Busaniche–Cignoli representation
(`Order.NelsonTwist.canonicalEquiv`) and uniqueness
(`Order.NelsonTwist.unique_heyting_and_filter`),
and Odintsov's subalgebra theorem (`Order.NelsonTwist.subalgebraFilter`,
`Order.NelsonTwist.coe_subalgebra_eq_twist`, `Order.NelsonTwist.subalgebraEquiv`).

## References

* A. Sendlewski (1990), Nelson algebras through Heyting ones: I, Studia Logica 49(1):105-126,
  doi:10.1007/bf00401557 — missing ## References entry in NelsonLattice.lean and
  NelsonTwist.lean.
* S. P. Odintsov (2004), On representation of N4-lattices, Studia Logica 76(3):385-405 —
  Odintsov's subalgebra theorem in NelsonTwist.lean lacks a bibliographic citation.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono (2007), Residuated Lattices: An Algebraic
  Glimpse at Substructural Logics, Studies in Logic and the Foundations of Mathematics 151 —
  missing ## References entry in NelsonLattice.lean for FL_ew-algebras.
* Paula Menchón, Ricardo O. Rodriguez, *Twist-structures isomorphic to modal Nelson lattices*,
  arXiv:2504.08109 (2025) (source licensed under CC BY 4.0).
-/

public section
namespace Order

section BooleanFilters
variable {H : Type*} [HeytingAlgebra H]
variable (H) in
/-- The dense filter of a Heyting algebra `H`, consisting of all elements `a` with `aᶜ = ⊥`. -/
def denseFilter : PFilter H := (IsPFilter.of_def (F := {a : H | aᶜ = ⊥}) ⟨⊤, compl_top⟩
  (fun a ha b hb ↦ ⟨a ⊓ b, by
    change (a ⊓ b)ᶜ = ⊥; rw [← compl_compl_compl (a ⊓ b), compl_compl_inf_distrib]
    change aᶜ = ⊥ at ha; change bᶜ = ⊥ at hb; rw [ha, hb, compl_bot, inf_idem, compl_top],
    inf_le_left, inf_le_right⟩)
  (fun {_ _} hxy hx ↦ le_bot_iff.mp ((compl_le_compl hxy).trans_eq hx))).toPFilter

@[simp, grind =] lemma mem_denseFilter_iff {a : H} : a ∈ denseFilter H ↔ aᶜ = ⊥ := by rfl

/-- An element of a Heyting algebra belongs to the dense filter iff `aᶜᶜ = ⊤`. -/
lemma mem_denseFilter_iff_compl_compl {a : H} : a ∈ denseFilter H ↔ aᶜᶜ = ⊤ :=
  ⟨fun h ↦ by rw [mem_denseFilter_iff.mp h, compl_bot],
    fun h ↦ mem_denseFilter_iff.mpr (by rw [← compl_compl_compl, h, compl_top])⟩

/-- A filter `F` of a Heyting algebra `H` is Boolean if it contains `denseFilter H`. -/
def IsBooleanFilter (F : PFilter H) : Prop := denseFilter H ≤ F

/-- Unfolding characterization of `Order.IsBooleanFilter`. -/
theorem isBooleanFilter_def (F : PFilter H) : IsBooleanFilter F ↔ denseFilter H ≤ F := by rfl

/-- Elementwise characterization of Boolean filters. -/
lemma isBooleanFilter_iff {F : PFilter H} :
    IsBooleanFilter F ↔ ∀ ⦃a : H⦄, aᶜ = ⊥ → a ∈ F := by rfl

/-- A filter `F` of a Heyting algebra `H` is Boolean iff `a ⊔ aᶜ ∈ F` for all `a : H`. -/
theorem isBooleanFilter_iff_sup_compl_mem {F : PFilter H} :
    IsBooleanFilter F ↔ ∀ a : H, a ⊔ aᶜ ∈ F :=
  ⟨fun hF a ↦ (isBooleanFilter_iff.mp hF) (by rw [compl_sup, inf_comm, compl_inf_self]),
    fun h ↦ isBooleanFilter_iff.mpr fun a ha ↦ by simpa [ha, sup_bot_eq] using h a⟩

private lemma himp_top_mem (F : PFilter H) {a b : H} (h : a ≤ b) : a ⇨ b ∈ F := by
  rw [himp_eq_top_iff.mpr h]; exact F.top_mem

private lemma himp_trans_mem (F : PFilter H) {a b c : H}
    (hab : a ⇨ b ∈ F) (hbc : b ⇨ c ∈ F) : a ⇨ c ∈ F :=
  F.mem_of_le (le_himp_iff.mpr himp_inf_himp_inf_le) (F.inf_mem hbc hab)

/-- Congruence `Setoid H` induced by an order filter `F` on a Heyting algebra `H`. -/
def heytingFilterSetoid (F : PFilter H) : Setoid H where
  r a b := a ⇨ b ∈ F ∧ b ⇨ a ∈ F
  iseqv := { refl := fun _ ↦ ⟨himp_top_mem F le_rfl, himp_top_mem F le_rfl⟩
             symm := fun h ↦ h.symm
             trans := fun h₁ h₂ ↦ ⟨himp_trans_mem F h₁.1 h₂.1, himp_trans_mem F h₂.2 h₁.2⟩ }

lemma heytingFilterSetoid_rel (F : PFilter H) {a b : H} :
    (heytingFilterSetoid F).r a b ↔ a ⇨ b ∈ F ∧ b ⇨ a ∈ F := by rfl

private lemma himp_himp_himp_mem (F : PFilter H) {a₁ a₂ b₁ b₂ : H}
    (ha : a₂ ⇨ a₁ ∈ F) (hb : b₁ ⇨ b₂ ∈ F) : (a₁ ⇨ b₁) ⇨ (a₂ ⇨ b₂) ∈ F := by
  refine F.mem_of_le (le_himp_iff.mpr (le_himp_iff.mpr ?_)) (F.inf_mem hb ha)
  calc (((b₁ ⇨ b₂) ⊓ (a₂ ⇨ a₁)) ⊓ (a₁ ⇨ b₁)) ⊓ a₂
      = (b₁ ⇨ b₂) ⊓ ((a₁ ⇨ b₁) ⊓ ((a₂ ⇨ a₁) ⊓ a₂)) := by ac_rfl
    _ ≤ (b₁ ⇨ b₂) ⊓ ((a₁ ⇨ b₁) ⊓ a₁) := inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le)
    _ ≤ (b₁ ⇨ b₂) ⊓ b₁ := inf_le_inf_left _ himp_inf_le
    _ ≤ b₂ := himp_inf_le

private lemma sup_himp_sup_mem (F : PFilter H) {a₁ a₂ b₁ b₂ : H}
    (ha : a₁ ⇨ a₂ ∈ F) (hb : b₁ ⇨ b₂ ∈ F) : (a₁ ⊔ b₁) ⇨ (a₂ ⊔ b₂) ∈ F := by
  rw [sup_himp_distrib]
  exact F.inf_mem (F.mem_of_le (himp_le_himp_left le_sup_left) ha)
    (F.mem_of_le (himp_le_himp_left le_sup_right) hb)

private lemma inf_himp_inf_mem (F : PFilter H) {a₁ a₂ b₁ b₂ : H}
    (ha : a₁ ⇨ a₂ ∈ F) (hb : b₁ ⇨ b₂ ∈ F) : (a₁ ⊓ b₁) ⇨ (a₂ ⊓ b₂) ∈ F := by
  rw [himp_inf_distrib]
  exact F.inf_mem (F.mem_of_le (himp_le_himp_right inf_le_left) ha)
    (F.mem_of_le (himp_le_himp_right inf_le_right) hb)

/-- Heyting algebra structure on the filter quotient `Quotient (heytingFilterSetoid F)`. -/
instance instHeytingAlgebraQuotientHeytingFilter (F : PFilter H) :
    HeytingAlgebra (Quotient (heytingFilterSetoid F)) where
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ ha _ _ hb ↦ by
    change (heytingFilterSetoid F).r _ _ at ha hb ⊢; rw [heytingFilterSetoid_rel] at ha hb ⊢
    exact ⟨sup_himp_sup_mem F ha.1 hb.1, sup_himp_sup_mem F ha.2 hb.2⟩
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ ha _ _ hb ↦ by
    change (heytingFilterSetoid F).r _ _ at ha hb ⊢; rw [heytingFilterSetoid_rel] at ha hb ⊢
    exact ⟨inf_himp_inf_mem F ha.1 hb.1, inf_himp_inf_mem F ha.2 hb.2⟩
  himp := Quotient.map₂ (· ⇨ ·) fun _ _ ha _ _ hb ↦ by
    change (heytingFilterSetoid F).r _ _ at ha hb ⊢; rw [heytingFilterSetoid_rel] at ha hb ⊢
    exact ⟨himp_himp_himp_mem F ha.2 hb.1, himp_himp_himp_mem F ha.1 hb.2⟩
  compl q := Quotient.map (·ᶜ) (fun _ _ hab ↦ by
    change _ ⇨ _ ∈ F ∧ _ ⇨ _ ∈ F; rw [← himp_bot, ← himp_bot]
    exact ⟨himp_himp_himp_mem F hab.2 (himp_top_mem F le_rfl),
      himp_himp_himp_mem F hab.1 (himp_top_mem F le_rfl)⟩) q
  top := Quotient.mk (heytingFilterSetoid F) ⊤; bot := Quotient.mk (heytingFilterSetoid F) ⊥
  le := Quotient.lift₂ (fun a b ↦ a ⇨ b ∈ F) fun _ _ _ _ ha hb ↦ by
    exact propext ⟨fun h ↦ himp_trans_mem F ha.2 (himp_trans_mem F h hb.1),
      fun h ↦ himp_trans_mem F ha.1 (himp_trans_mem F h hb.2)⟩
  le_refl := Quotient.ind fun _ ↦ by exact himp_top_mem F le_rfl
  le_trans := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ hab hbc ↦ by
    exact himp_trans_mem F hab hbc
  le_antisymm := Quotient.ind₂ fun _ _ hab hba ↦
    Quotient.sound ((heytingFilterSetoid_rel F).mpr ⟨hab, hba⟩)
  le_sup_left := Quotient.ind₂ fun _ _ ↦ by exact himp_top_mem F le_sup_left
  le_sup_right := Quotient.ind₂ fun _ _ ↦ by exact himp_top_mem F le_sup_right
  sup_le := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ hac hbc ↦
    by change (_ ⊔ _) ⇨ _ ∈ F; rw [sup_himp_distrib]; exact F.inf_mem hac hbc
  inf_le_left := Quotient.ind₂ fun _ _ ↦ by exact himp_top_mem F inf_le_left
  inf_le_right := Quotient.ind₂ fun _ _ ↦ by exact himp_top_mem F inf_le_right
  le_inf := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ hca hcb ↦
    by change _ ⇨ (_ ⊓ _) ∈ F; rw [himp_inf_distrib]; exact F.inf_mem hca hcb
  le_top := Quotient.ind fun _ ↦ by exact himp_top_mem F le_top
  bot_le := Quotient.ind fun _ ↦ by exact himp_top_mem F bot_le
  le_himp_iff := Quotient.ind fun _ ↦ Quotient.ind₂ fun _ _ ↦
    by change _ ⇨ (_ ⇨ _) ∈ F ↔ (_ ⊓ _) ⇨ _ ∈ F; rw [himp_himp]
  himp_bot := Quotient.ind fun a ↦ Quotient.sound (by
    change (a ⇨ ⊥) ⇨ aᶜ ∈ F ∧ aᶜ ⇨ (a ⇨ ⊥) ∈ F
    rw [himp_bot]; exact ⟨himp_top_mem F le_rfl, himp_top_mem F le_rfl⟩)

private lemma quotient_mk_eq_top_iff (F : PFilter H) {a : H} :
    (Quotient.mk (heytingFilterSetoid F) a : Quotient (heytingFilterSetoid F)) = ⊤ ↔ a ∈ F := by
  change Quotient.mk (heytingFilterSetoid F) a = Quotient.mk (heytingFilterSetoid F) ⊤ ↔ _
  rw [Quotient.eq, heytingFilterSetoid_rel, himp_top, top_himp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨F.top_mem, h⟩⟩

private lemma quotient_mk_sup_compl (F : PFilter H) (a : H) :
    (Quotient.mk (heytingFilterSetoid F) a : Quotient (heytingFilterSetoid F)) ⊔
      (Quotient.mk (heytingFilterSetoid F) a)ᶜ = Quotient.mk (heytingFilterSetoid F) (a ⊔ aᶜ) :=
  Quotient.sound ((heytingFilterSetoid_rel F).mpr ⟨himp_top_mem F le_rfl, himp_top_mem F le_rfl⟩)

/-- Sendlewski's quotient characterization: a filter `F` is Boolean iff the Heyting quotient
`Quotient (heytingFilterSetoid F)` satisfies excluded middle `q ⊔ qᶜ = ⊤`. -/
theorem isBooleanFilter_iff_quotient_isBoolean {F : PFilter H} :
    IsBooleanFilter F ↔ ∀ q : Quotient (heytingFilterSetoid F), q ⊔ qᶜ = ⊤ := by
  rw [isBooleanFilter_iff_sup_compl_mem]
  refine ⟨fun h q ↦ ?_, fun h a ↦ ?_⟩
  · induction q using Quotient.ind with
    | _ a => rw [quotient_mk_sup_compl, quotient_mk_eq_top_iff]; exact h a
  · rw [← quotient_mk_eq_top_iff, ← quotient_mk_sup_compl]
    exact h (Quotient.mk (heytingFilterSetoid F) a)

/-- Boolean algebra structure on `Quotient (heytingFilterSetoid F)` when `F` is Boolean. -/
abbrev booleanAlgebraQuotient {F : PFilter H} (hF : IsBooleanFilter F) :
    BooleanAlgebra (Quotient (heytingFilterSetoid F)) := BooleanAlgebra.ofRegular fun q ↦ by
  rw [isBooleanFilter_iff_quotient_isBoolean.mp hF q]; exact Heyting.isRegular_top
end BooleanFilters

/-- Bundled Boolean filter of a Heyting algebra `H`, containing `denseFilter H`. -/
structure BooleanFilter (H : Type*) [HeytingAlgebra H] extends PFilter H where
  /-- Containment of the dense filter. -/ isBoolean' : IsBooleanFilter toPFilter
namespace BooleanFilter
section API
variable {H : Type*} [HeytingAlgebra H]
instance instSetLike : SetLike (BooleanFilter H) H where
  coe F := (F.toPFilter : Set H)
  coe_injective F G h := by cases F; cases G; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (BooleanFilter H) := .ofSetLike (BooleanFilter H)

@[ext] lemma ext {F G : BooleanFilter H} (h : ∀ a, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h

/-- Order characterization of `BooleanFilter H` via underlying `PFilter H`. -/
lemma le_def {F G : BooleanFilter H} : F ≤ G ↔ F.toPFilter ≤ G.toPFilter := by rfl

@[simp] lemma coe_toPFilter (F : BooleanFilter H) : (F.toPFilter : Set H) = F := by rfl

lemma mem_toPFilter {F : BooleanFilter H} {a : H} : a ∈ F.toPFilter ↔ a ∈ F := by rfl

/-- Every `BooleanFilter H` satisfies `Order.IsBooleanFilter`. -/
lemma isBoolean (F : BooleanFilter H) : IsBooleanFilter F.toPFilter := F.isBoolean'

/-- Every dense element (`aᶜ = ⊥`) belongs to every Boolean filter. -/
lemma mem_of_compl_eq_bot (F : BooleanFilter H) {a : H} (ha : aᶜ = ⊥) : a ∈ F :=
  (isBooleanFilter_iff.mp F.isBoolean) ha

/-- Every Boolean filter contains `a ⊔ aᶜ` for all `a : H`. -/
lemma sup_compl_mem (F : BooleanFilter H) (a : H) : a ⊔ aᶜ ∈ F :=
  isBooleanFilter_iff_sup_compl_mem.mp F.isBoolean a

@[simp] lemma top_mem (F : BooleanFilter H) : (⊤ : H) ∈ F := F.toPFilter.top_mem

lemma inf_mem (F : BooleanFilter H) {a b : H} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F :=
  F.toPFilter.inf_mem ha hb

@[simp] lemma inf_mem_iff (F : BooleanFilter H) {a b : H} : a ⊓ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  F.toPFilter.inf_mem_iff

lemma mem_of_le (F : BooleanFilter H) {a b : H} (hab : a ≤ b) (ha : a ∈ F) : b ∈ F :=
  F.toPFilter.mem_of_le hab ha

instance instBoundedOrder : BoundedOrder (BooleanFilter H) where
  bot := ⟨denseFilter H, (isBooleanFilter_def _).mpr le_rfl⟩
  top := ⟨⊤, (isBooleanFilter_def _).mpr le_top⟩
  bot_le F := le_def.mpr ((isBooleanFilter_def _).mp F.isBoolean)
  le_top F := le_def.mpr (le_top (a := F.toPFilter))

instance instLattice : Lattice (BooleanFilter H) where
  inf F₁ F₂ := ⟨(IsPFilter.of_def (F := (F₁ : Set H) ∩ (F₂ : Set H)) ⟨⊤, F₁.top_mem, F₂.top_mem⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, ⟨F₁.inf_mem ha.1 hb.1, F₂.inf_mem ha.2 hb.2⟩,
      inf_le_left, inf_le_right⟩)
    (fun {_ _} hxy hx ↦ ⟨F₁.mem_of_le hxy hx.1, F₂.mem_of_le hxy hx.2⟩)).toPFilter,
    isBooleanFilter_iff.mpr fun _ ha ↦ ⟨F₁.mem_of_compl_eq_bot ha, F₂.mem_of_compl_eq_bot ha⟩⟩
  sup F₁ F₂ := ⟨(IsPFilter.of_def (F := {a : H | ∃ x ∈ F₁, ∃ y ∈ F₂, x ⊓ y ≤ a})
    ⟨⊤, ⊤, F₁.top_mem, ⊤, F₂.top_mem, le_top⟩
    (fun a ⟨x₁, hx₁, y₁, hy₁, ha⟩ b ⟨x₂, hx₂, y₂, hy₂, hb⟩ ↦
      ⟨a ⊓ b, ⟨x₁ ⊓ x₂, F₁.inf_mem hx₁ hx₂, y₁ ⊓ y₂, F₂.inf_mem hy₁ hy₂,
        le_inf ((inf_le_inf inf_le_left inf_le_left).trans ha)
          ((inf_le_inf inf_le_right inf_le_right).trans hb)⟩, inf_le_left, inf_le_right⟩)
    (fun {_ _} hab ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.trans hab⟩)).toPFilter,
    isBooleanFilter_iff.mpr fun a ha ↦ ⟨a, F₁.mem_of_compl_eq_bot ha, ⊤, F₂.top_mem, inf_le_left⟩⟩
  inf_le_left _ _ _ ha := ha.1; inf_le_right _ _ _ ha := ha.2
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  le_sup_left _ F₂ a ha := ⟨a, ha, ⊤, F₂.top_mem, inf_le_left⟩
  le_sup_right F₁ _ a ha := ⟨⊤, F₁.top_mem, a, ha, inf_le_right⟩
  sup_le _ _ F₃ h₁ h₂ _ := fun ⟨_, hx, _, hy, hxy⟩ ↦ F₃.mem_of_le hxy (F₃.inf_mem (h₁ hx) (h₂ hy))

@[simp] lemma mem_bot {a : H} : a ∈ (⊥ : BooleanFilter H) ↔ aᶜ = ⊥ := mem_denseFilter_iff

@[simp] lemma mem_top (a : H) : a ∈ (⊤ : BooleanFilter H) :=
  (PFilter.mem_mk a _).mpr (LowerSet.mem_top : OrderDual.toDual a ∈ (⊤ : Ideal Hᵒᵈ))

@[simp] lemma mem_inf {F₁ F₂ : BooleanFilter H} {a : H} : a ∈ F₁ ⊓ F₂ ↔ a ∈ F₁ ∧ a ∈ F₂ := by rfl

lemma mem_sup {F₁ F₂ : BooleanFilter H} {a : H} :
    a ∈ F₁ ⊔ F₂ ↔ ∃ x ∈ F₁, ∃ y ∈ F₂, x ⊓ y ≤ a := by rfl
end API
section Comap
variable {H₁ H₂ H₃ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂] [HeytingAlgebra H₃]
/-- Preimage of a Boolean filter along a Heyting homomorphism. -/
def comap (f : HeytingHom H₁ H₂) (F : BooleanFilter H₂) : BooleanFilter H₁ where
  toPFilter := (IsPFilter.of_def (F := f ⁻¹' F) ⟨⊤, by simp [map_top]⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, by
      change f (a ⊓ b) ∈ F; rw [map_inf]; exact F.inf_mem ha hb, inf_le_left, inf_le_right⟩)
    (fun {_ _} hxy hx ↦ F.mem_of_le (OrderHomClass.mono f hxy) hx)).toPFilter
  isBoolean' := isBooleanFilter_iff.mpr fun a ha ↦
    F.mem_of_compl_eq_bot (by change (f a)ᶜ = ⊥; rw [← map_compl f, ha, map_bot])

@[simp, grind =] lemma mem_comap {f : HeytingHom H₁ H₂} {F : BooleanFilter H₂} {a : H₁} :
    a ∈ F.comap f ↔ f a ∈ F := by rfl

@[simp] lemma comap_id (F : BooleanFilter H₁) : F.comap (HeytingHom.id H₁) = F := ext fun _ ↦ .rfl

lemma comap_comp (g : HeytingHom H₂ H₃) (f : HeytingHom H₁ H₂) (F : BooleanFilter H₃) :
    F.comap (g.comp f) = (F.comap g).comap f := ext fun _ ↦ Iff.rfl

lemma comap_mono {f : HeytingHom H₁ H₂} {F₁ F₂ : BooleanFilter H₂} (h : F₁ ≤ F₂) :
    F₁.comap f ≤ F₂.comap f := fun _ ha ↦ h ha
end Comap
end BooleanFilter
variable (H : Type*) [HeytingAlgebra H] in
/-- The smallest Boolean filter `⊥` of `H`, equal to `Order.denseFilter H`. -/
abbrev denseBooleanFilter : BooleanFilter H := ⊥

variable (H : Type*) [HeytingAlgebra H] in
/-- The largest Boolean filter `⊤` of `H`, consisting of all elements of `H`. -/
abbrev fullBooleanFilter : BooleanFilter H := ⊤
namespace NelsonLattice
/-- Canonical Boolean filter on the skeleton Heyting algebra `IdempotentHeyting A`. -/
def canonicalBooleanFilter (A : Type*) [NelsonLattice A] :
    BooleanFilter (IdempotentHeyting A) where
  toPFilter := canonicalFilter A
  isBoolean' _ hx := compl_eq_bot_mem_canonicalFilter (mem_denseFilter_iff.mp hx)

lemma toPFilter_canonicalBooleanFilter (A : Type*) [NelsonLattice A] :
    (canonicalBooleanFilter A).toPFilter = canonicalFilter A := by rfl

@[simp, grind =] lemma mem_canonicalBooleanFilter_iff {A : Type*} [NelsonLattice A]
    {x : IdempotentHeyting A} : x ∈ canonicalBooleanFilter A ↔ x ∈ canonicalFilter A := by rfl
end NelsonLattice

/-- Nelson twist-structure `R(H, F)` over a Heyting algebra `H` and Boolean filter `F`. -/
structure NelsonTwist {H : Type*} [HeytingAlgebra H] (F : BooleanFilter H) where
  /-- Positive (truth) coordinate in `H`. -/ fst : H
  /-- Negative (falsity) coordinate in `H`. -/ snd : H
  /-- Disjointness of truth and falsity coordinates: `fst ⊓ snd = ⊥`. -/ disjoint' : fst ⊓ snd = ⊥
  /-- Boolean-filter condition: `fst ⊔ snd ∈ F`. -/ sup_mem' : fst ⊔ snd ∈ F
namespace NelsonTwist
section Algebra
variable {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H}
@[ext] lemma ext {a b : NelsonTwist F} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

lemma disjoint (a : NelsonTwist F) : a.fst ⊓ a.snd = ⊥ := a.disjoint'

lemma sup_mem (a : NelsonTwist F) : a.fst ⊔ a.snd ∈ F := a.sup_mem'

private lemma snd_le_compl_fst (a : NelsonTwist F) : a.snd ≤ a.fstᶜ :=
  le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr a.disjoint)

private lemma fst_le_compl_snd (a : NelsonTwist F) : a.fst ≤ a.sndᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr a.disjoint)

instance instPartialOrder : PartialOrder (NelsonTwist F) where
  le a b := a.fst ≤ b.fst ∧ b.snd ≤ a.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩; le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)

lemma le_def {a b : NelsonTwist F} : a ≤ b ↔ a.fst ≤ b.fst ∧ b.snd ≤ a.snd := by rfl

@[simp, grind =] lemma mk_le_mk {x y s t : H} {h₁ : x ⊓ y = ⊥} {h₂ : x ⊔ y ∈ F}
    {h₃ : s ⊓ t = ⊥} {h₄ : s ⊔ t ∈ F} :
    (⟨x, y, h₁, h₂⟩ : NelsonTwist F) ≤ ⟨s, t, h₃, h₄⟩ ↔ x ≤ s ∧ t ≤ y := by rfl

private lemma twist_sup_disjoint (a b : NelsonTwist F) :
    (a.fst ⊔ b.fst) ⊓ (a.snd ⊓ b.snd) = ⊥ := by
  rw [inf_sup_right, ← inf_assoc, a.disjoint, bot_inf_eq, bot_sup_eq, inf_comm a.snd, ← inf_assoc,
    b.disjoint, bot_inf_eq]

private lemma twist_inf_disjoint (a b : NelsonTwist F) :
    (a.fst ⊓ b.fst) ⊓ (a.snd ⊔ b.snd) = ⊥ := by
  rw [inf_sup_left, inf_right_comm, a.disjoint, bot_inf_eq, bot_sup_eq, inf_assoc, b.disjoint,
    inf_bot_eq]

private lemma twist_mul_disjoint (a b : NelsonTwist F) :
    (a.fst ⊓ b.fst) ⊓ ((a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd)) = ⊥ :=
  le_bot_iff.mp <| (le_inf (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)).trans
    ((inf_le_inf_right _ inf_himp_le).trans (by rw [inf_comm, b.disjoint]))

private lemma twist_mul_sup_mem (a b : NelsonTwist F) :
    (a.fst ⊓ b.fst) ⊔ ((a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd)) ∈ F := by
  rw [sup_inf_left, sup_inf_right, sup_inf_right]
  refine F.inf_mem (F.inf_mem ?_ (F.mem_of_le (sup_le_sup_left le_himp _) b.sup_mem))
    (F.inf_mem (F.mem_of_le (sup_le_sup_left le_himp _) a.sup_mem) ?_)
  · exact F.mem_of_le (sup_le_sup_left (by rw [← himp_bot]; exact himp_le_himp_left bot_le) _)
      (F.sup_compl_mem a.fst)
  · exact F.mem_of_le (sup_le_sup_left (by rw [← himp_bot]; exact himp_le_himp_left bot_le) _)
      (F.sup_compl_mem b.fst)

private lemma twist_himp_disjoint (a b : NelsonTwist F) :
    ((a.fst ⇨ b.fst) ⊓ (b.snd ⇨ a.snd)) ⊓ (a.fst ⊓ b.snd) = ⊥ :=
  le_bot_iff.mp <| (le_inf (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)).trans
    ((inf_le_inf_right _ himp_inf_le).trans b.disjoint.le)

private lemma twist_himp_sup_mem (a b : NelsonTwist F) :
    ((a.fst ⇨ b.fst) ⊓ (b.snd ⇨ a.snd)) ⊔ (a.fst ⊓ b.snd) ∈ F := by
  rw [sup_inf_right, sup_inf_left, sup_inf_left]
  refine F.inf_mem (F.inf_mem ?_ (F.mem_of_le (sup_le_sup_right le_himp _) b.sup_mem))
    (F.inf_mem ?_ ?_)
  · exact F.mem_of_le (sup_le_sup_right compl_le_himp _)
      (by rw [sup_comm]; exact F.sup_compl_mem a.fst)
  · exact F.mem_of_le (sup_le_sup_right le_himp _) (by rw [sup_comm]; exact a.sup_mem)
  · exact F.mem_of_le (sup_le_sup_right compl_le_himp _)
      (by rw [sup_comm]; exact F.sup_compl_mem b.snd)

instance instBoundedOrder : BoundedOrder (NelsonTwist F) where
  top := ⟨⊤, ⊥, inf_bot_eq ⊤, by rw [sup_bot_eq]; exact F.top_mem⟩
  bot := ⟨⊥, ⊤, bot_inf_eq ⊤, by rw [bot_sup_eq]; exact F.top_mem⟩
  le_top _ := ⟨le_top, bot_le⟩; bot_le _ := ⟨bot_le, le_top⟩

instance instLattice : Lattice (NelsonTwist F) where
  sup a b := ⟨a.fst ⊔ b.fst, a.snd ⊓ b.snd, by exact twist_sup_disjoint a b, by
    rw [sup_inf_left]
    exact F.inf_mem (F.mem_of_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) a.sup_mem)
      (F.mem_of_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right) b.sup_mem)⟩
  inf a b := ⟨a.fst ⊓ b.fst, a.snd ⊔ b.snd, by exact twist_inf_disjoint a b, by
    rw [sup_inf_right]
    exact F.inf_mem (F.mem_of_le (sup_le le_sup_left (le_sup_left.trans le_sup_right)) a.sup_mem)
      (F.mem_of_le (sup_le le_sup_left (le_sup_right.trans le_sup_right)) b.sup_mem)⟩
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩; le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩; inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

instance instCommMonoid : CommMonoid (NelsonTwist F) where
  one := ⟨⊤, ⊥, inf_bot_eq ⊤, by rw [sup_bot_eq]; exact F.top_mem⟩
  mul a b := ⟨a.fst ⊓ b.fst, (a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd),
    by exact twist_mul_disjoint a b, by exact twist_mul_sup_mem a b⟩
  mul_assoc a b c := ext (inf_assoc _ _ _) (by
    change ((a.fst ⊓ b.fst) ⇨ c.snd) ⊓ (c.fst ⇨ ((a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd))) =
      (a.fst ⇨ ((b.fst ⇨ c.snd) ⊓ (c.fst ⇨ b.snd))) ⊓ ((b.fst ⊓ c.fst) ⇨ a.snd)
    rw [← himp_himp, ← himp_himp, himp_inf_distrib, himp_inf_distrib,
      himp_left_comm c.fst a.fst b.snd, himp_left_comm c.fst b.fst a.snd, inf_assoc])
  one_mul a := ext (top_inf_eq _) (by
    change (⊤ ⇨ a.snd) ⊓ (a.fst ⇨ ⊥) = a.snd
    rw [top_himp, himp_bot, inf_eq_left.mpr (snd_le_compl_fst a)])
  mul_one a := ext (inf_top_eq _) (by
    change (a.fst ⇨ ⊥) ⊓ (⊤ ⇨ a.snd) = a.snd
    rw [top_himp, himp_bot, inf_eq_right.mpr (snd_le_compl_fst a)])
  mul_comm a b := ext (inf_comm _ _) (inf_comm _ _)

instance instHImp : HImp (NelsonTwist F) where
  himp a b := ⟨(a.fst ⇨ b.fst) ⊓ (b.snd ⇨ a.snd), a.fst ⊓ b.snd,
    by exact twist_himp_disjoint a b, by exact twist_himp_sup_mem a b⟩

instance instFLewAlgebra : FLewAlgebra (NelsonTwist F) where
  one_eq_top := rfl; le_top := instBoundedOrder.le_top; bot_le := instBoundedOrder.bot_le
  mul_le_iff_le_himp {a b c} := by
    change a.fst ⊓ b.fst ≤ c.fst ∧ c.snd ≤ (a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd) ↔
      b.fst ≤ (a.fst ⇨ c.fst) ⊓ (c.snd ⇨ a.snd) ∧ a.fst ⊓ c.snd ≤ b.snd
    simp only [le_inf_iff, le_himp_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨inf_comm b.fst a.fst ▸ h1, inf_comm b.fst c.snd ▸ h3⟩,
        inf_comm a.fst c.snd ▸ h2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨inf_comm a.fst b.fst ▸ h1, inf_comm c.snd a.fst ▸ h3,
        inf_comm c.snd b.fst ▸ h2⟩⟩

@[simp, grind =] lemma fst_top : (⊤ : NelsonTwist F).fst = ⊤ := by rfl

@[simp, grind =] lemma snd_top : (⊤ : NelsonTwist F).snd = ⊥ := by rfl

@[simp, grind =] lemma fst_bot : (⊥ : NelsonTwist F).fst = ⊥ := by rfl

@[simp, grind =] lemma snd_bot : (⊥ : NelsonTwist F).snd = ⊤ := by rfl

@[simp, grind =] lemma fst_sup (a b : NelsonTwist F) : (a ⊔ b).fst = a.fst ⊔ b.fst := by rfl

@[simp, grind =] lemma snd_sup (a b : NelsonTwist F) : (a ⊔ b).snd = a.snd ⊓ b.snd := by rfl

@[simp, grind =] lemma fst_inf (a b : NelsonTwist F) : (a ⊓ b).fst = a.fst ⊓ b.fst := by rfl

@[simp, grind =] lemma snd_inf (a b : NelsonTwist F) : (a ⊓ b).snd = a.snd ⊔ b.snd := by rfl

@[simp, grind =] lemma fst_one : (1 : NelsonTwist F).fst = ⊤ := by rfl

@[simp, grind =] lemma snd_one : (1 : NelsonTwist F).snd = ⊥ := by rfl

@[simp, grind =] lemma fst_mul (a b : NelsonTwist F) : (a * b).fst = a.fst ⊓ b.fst := by rfl

@[simp, grind =] lemma snd_mul (a b : NelsonTwist F) :
    (a * b).snd = (a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd) := by rfl

@[simp, grind =] lemma fst_himp (a b : NelsonTwist F) :
    (a ⇨ b).fst = (a.fst ⇨ b.fst) ⊓ (b.snd ⇨ a.snd) := by rfl

@[simp, grind =] lemma snd_himp (a b : NelsonTwist F) : (a ⇨ b).snd = a.fst ⊓ b.snd := by rfl

@[simp, grind =] lemma fst_sneg (a : NelsonTwist F) : (FLewAlgebra.sneg a).fst = a.snd := by
  rw [FLewAlgebra.sneg_eq_himp_bot, fst_himp, fst_bot, snd_bot, himp_bot, top_himp,
    inf_eq_right.mpr (snd_le_compl_fst a)]

@[simp, grind =] lemma snd_sneg (a : NelsonTwist F) : (FLewAlgebra.sneg a).snd = a.fst := by
  rw [FLewAlgebra.sneg_eq_himp_bot, snd_himp, snd_bot, inf_top_eq]

@[simp, grind =] lemma fst_sq (a : NelsonTwist F) : (a ^ 2).fst = a.fst := by
  rw [sq, fst_mul, inf_idem]

@[simp, grind =] lemma snd_sq (a : NelsonTwist F) : (a ^ 2).snd = a.fstᶜ := by
  rw [sq, snd_mul, inf_idem]
  refine le_antisymm (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (by
    rw [inf_comm, himp_inf_self, inf_comm, a.disjoint]))) ?_
  rw [← himp_bot]; exact himp_le_himp_left bot_le

instance instNelsonLattice : NelsonLattice (NelsonTwist F) where
  sneg_sneg a := ext (by simp) (by simp)
  nelson_ax a b := by
    rw [FLewAlgebra.himp_eq_top_iff, le_def]
    simp only [fst_inf, snd_inf, fst_himp, snd_himp, fst_sq, snd_sq, fst_sneg, snd_sneg]
    exact ⟨le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left),
      le_sup_of_le_right (inf_comm a.fst b.snd).le⟩

@[simp, grind =] lemma fst_wneg (a : NelsonTwist F) : (NelsonLattice.wneg a).fst = a.fstᶜ := by
  rw [NelsonLattice.wneg_eq, fst_himp, fst_sq, snd_sq, fst_bot, snd_bot, himp_bot, top_himp,
    inf_idem]

@[simp, grind =] lemma snd_wneg (a : NelsonTwist F) : (NelsonLattice.wneg a).snd = a.fst := by
  rw [NelsonLattice.wneg_eq, snd_himp, fst_sq, snd_bot, inf_top_eq]
end Algebra
section Functoriality
variable {H : Type*} [HeytingAlgebra H] {F₁ F₂ : BooleanFilter H}
/-- Inclusion of `NelsonTwist F₁` into `NelsonTwist F₂` whenever `F₁ ≤ F₂`. -/
def inclusion (h : F₁ ≤ F₂) : NelsonHom (NelsonTwist F₁) (NelsonTwist F₂) where
  toFun a := ⟨a.fst, a.snd, a.disjoint, h a.sup_mem⟩
  map_sup' _ _ := ext rfl rfl; map_inf' _ _ := ext rfl rfl; map_mul' _ _ := ext rfl rfl
  map_himp' _ _ := ext rfl rfl; map_bot' := ext rfl rfl

@[simp, grind =] lemma fst_inclusion (h : F₁ ≤ F₂) (a : NelsonTwist F₁) :
    (inclusion h a).fst = a.fst := by rfl

@[simp, grind =] lemma snd_inclusion (h : F₁ ≤ F₂) (a : NelsonTwist F₁) :
    (inclusion h a).snd = a.snd := by rfl

/-- Subalgebra of `NelsonTwist F₂` formed by the range of `inclusion h` for `h : F₁ ≤ F₂`. -/
def subalgebraOfLe (h : F₁ ≤ F₂) : NelsonSubalgebra (NelsonTwist F₂) where
  carrier := {a : NelsonTwist F₂ | ∃ b : NelsonTwist F₁, inclusion h b = a}
  top_mem' := ⟨⊤, ext rfl rfl⟩; bot_mem' := ⟨⊥, ext rfl rfl⟩
  sup_mem' _ _ := fun ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ ⟨a' ⊔ b', by rw [← ha', ← hb', (inclusion h).map_sup]⟩
  inf_mem' _ _ := fun ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ ⟨a' ⊓ b', by rw [← ha', ← hb', (inclusion h).map_inf]⟩
  mul_mem' _ _ := fun ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ ⟨a' * b', by rw [← ha', ← hb', (inclusion h).map_mul]⟩
  himp_mem' _ _ := fun ⟨a', ha'⟩ ⟨b', hb'⟩ ↦
    ⟨a' ⇨ b', by rw [← ha', ← hb', (inclusion h).map_himp]⟩

lemma mem_subalgebraOfLe_iff (h : F₁ ≤ F₂) {a : NelsonTwist F₂} :
    a ∈ subalgebraOfLe h ↔ a.fst ⊔ a.snd ∈ F₁ :=
  ⟨fun ⟨b, hb⟩ ↦ by rw [← hb, fst_inclusion, snd_inclusion]; exact b.sup_mem,
    fun ha ↦ ⟨⟨a.fst, a.snd, a.disjoint, ha⟩, ext rfl rfl⟩⟩

theorem coe_subalgebraOfLe_eq (h : F₁ ≤ F₂) :
    (subalgebraOfLe h : Set (NelsonTwist F₂)) = {a | a.fst ⊔ a.snd ∈ F₁} :=
  Set.ext fun _ ↦ mem_subalgebraOfLe_iff h

/-- Filter inclusion `F₁ ≤ F₂` holds iff `NelsonTwist F₁` embeds coordinatewise into
`NelsonTwist F₂`. -/
theorem le_iff_exists_inclusion_range :
    F₁ ≤ F₂ ↔ ∃ f : NelsonHom (NelsonTwist F₁) (NelsonTwist F₂),
      ∀ a, (f a).fst = a.fst ∧ (f a).snd = a.snd := by
  refine ⟨fun h ↦ ⟨inclusion h, fun _ ↦ ⟨rfl, rfl⟩⟩, fun ⟨f, hf⟩ x hx ↦ ?_⟩
  let a : NelsonTwist F₁ := ⟨x, ⊥, inf_bot_eq x, by simpa using hx⟩
  obtain ⟨h1, h2⟩ := hf a; have hmem := (f a).sup_mem; rw [h1, h2] at hmem; simpa [a] using hmem
variable {H₁ H₂ H₃ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂] [HeytingAlgebra H₃]
/-- Functorial map `NelsonTwist F₁ → NelsonTwist F₂` induced by `f : HeytingHom H₁ H₂` with
`F₁ ≤ F₂.comap f`. -/
def map (f : HeytingHom H₁ H₂) {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hf : F₁ ≤ F₂.comap f) : NelsonHom (NelsonTwist F₁) (NelsonTwist F₂) where
  toFun a := ⟨f a.fst, f a.snd, by rw [← map_inf, a.disjoint, map_bot], by
    have hmem : a.fst ⊔ a.snd ∈ F₂.comap f := hf a.sup_mem
    rwa [BooleanFilter.mem_comap, map_sup] at hmem⟩
  map_sup' a b := ext (by simp [map_sup]) (by simp [map_inf])
  map_inf' a b := ext (by simp [map_inf]) (by simp [map_sup])
  map_mul' a b := ext (by simp [map_inf]) (by simp [map_inf, map_himp])
  map_himp' a b := ext (by simp [map_inf, map_himp]) (by simp [map_inf])
  map_bot' := ext (by simp [map_bot]) (by simp [map_top])

@[simp, grind =] lemma fst_map (f : HeytingHom H₁ H₂) {F₁ : BooleanFilter H₁}
    {F₂ : BooleanFilter H₂} (hf : F₁ ≤ F₂.comap f) (a : NelsonTwist F₁) :
    (map f hf a).fst = f a.fst := by rfl

@[simp, grind =] lemma snd_map (f : HeytingHom H₁ H₂) {F₁ : BooleanFilter H₁}
    {F₂ : BooleanFilter H₂} (hf : F₁ ≤ F₂.comap f) (a : NelsonTwist F₁) :
    (map f hf a).snd = f a.snd := by rfl

lemma map_id (F : BooleanFilter H₁) :
    map (HeytingHom.id H₁) (fun _ h ↦ BooleanFilter.mem_comap.mpr h) =
      NelsonHom.id (NelsonTwist F) := NelsonHom.ext fun _ ↦ ext (by simp) (by simp)

lemma map_comp (g : HeytingHom H₂ H₃) (f : HeytingHom H₁ H₂)
    {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂} {F₃ : BooleanFilter H₃}
    (hf : F₁ ≤ F₂.comap f) (hg : F₂ ≤ F₃.comap g) :
    map (g.comp f) (fun _ h ↦ BooleanFilter.mem_comap.mpr (by
      rw [HeytingHom.comp_apply]; exact BooleanFilter.mem_comap.mp (hg (hf h)))) =
      (map g hg).comp (map f hf) := NelsonHom.ext fun _ ↦ ext (by simp) (by simp)
end Functoriality
end NelsonTwist
namespace NelsonHom
open NelsonLattice
variable {A B : Type*} [NelsonLattice A] [NelsonLattice B]
/-- Induced `HeytingHom` between idempotent Heyting skeletons `IdempotentHeyting A` and
`IdempotentHeyting B`. -/
def idempotentHeytingHom (g : NelsonHom A B) :
    HeytingHom (IdempotentHeyting A) (IdempotentHeyting B) where
  toFun x := ⟨g x.val, by rw [← g.map_pow, x.property]⟩
  map_sup' x y := IdempotentHeyting.ext (by simp [IdempotentHeyting.val_sup, g.map_sup])
  map_inf' x y := IdempotentHeyting.ext (by simp [IdempotentHeyting.val_inf])
  map_bot' := IdempotentHeyting.ext (by simp [IdempotentHeyting.val_bot, g.map_bot])
  map_himp' x y := IdempotentHeyting.ext (by simp [IdempotentHeyting.val_himp, g.map_himp])

@[simp, grind =] lemma val_idempotentHeytingHom (g : NelsonHom A B)
    (x : NelsonLattice.IdempotentHeyting A) : (g.idempotentHeytingHom x).val = g x.val := by rfl

/-- Any `NelsonHom` maps the canonical Boolean filter of `A` into that of `B`. -/
theorem idempotentHeytingHom_mem_canonicalBooleanFilter (g : NelsonHom A B)
    {x : NelsonLattice.IdempotentHeyting A} (hx : x ∈ NelsonLattice.canonicalBooleanFilter A) :
    g.idempotentHeytingHom x ∈ NelsonLattice.canonicalBooleanFilter B := by
  rw [NelsonLattice.mem_canonicalBooleanFilter_iff, NelsonLattice.mem_canonicalFilter_iff] at hx ⊢
  rcases hx with ⟨a, ha⟩
  exact ⟨g a, by rw [val_idempotentHeytingHom, ha, g.map_pow, g.map_sup, g.map_sneg]⟩

lemma canonicalBooleanFilter_le_comap (g : NelsonHom A B) :
    NelsonLattice.canonicalBooleanFilter A ≤
      (NelsonLattice.canonicalBooleanFilter B).comap g.idempotentHeytingHom :=
  fun _ hx ↦ g.idempotentHeytingHom_mem_canonicalBooleanFilter hx
end NelsonHom
namespace NelsonTwist
section Representation
open FLewAlgebra NelsonLattice
section Canonical
variable {A : Type*} [NelsonLattice A]
private lemma canonical_disjoint (a : A) :
    (⟨a ^ 2, sq_idem a⟩ : IdempotentHeyting A) ⊓ ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩ = ⊥ := by
  apply IdempotentHeyting.ext
  rw [IdempotentHeyting.val_inf, IdempotentHeyting.val_bot, ← inf_sq_eq_sq_mul_sq]
  exact le_bot_iff.mp ((inf_sq_eq_sq_mul_sq a (sneg a)).le.trans
    ((ResiduatedLattice.mul_mono (sq_le_self a) (sq_le_self (sneg a))).trans
      (mul_sneg_le_bot a).le))

private lemma canonical_sup_mem (a : A) :
    (⟨a ^ 2, sq_idem a⟩ : IdempotentHeyting A) ⊔ ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩ ∈
      canonicalBooleanFilter A := by
  rw [mem_canonicalBooleanFilter_iff, mem_canonicalFilter_iff]
  exact ⟨a, by rw [IdempotentHeyting.val_sup, sup_sq_eq_sq_sup_sq]⟩

private lemma canonical_inv_spec (p : NelsonTwist (canonicalBooleanFilter A)) :
    ∃! c : A, c ^ 2 = p.fst.val ^ 2 ∧ (sneg c) ^ 2 = p.snd.val ^ 2 := by
  refine existsUnique_sq_eq_and_sneg_sq_eq ?_ ?_
  · rw [inf_sq_eq_sq_mul_sq, p.fst.property, p.snd.property, ← IdempotentHeyting.val_inf,
      p.disjoint, IdempotentHeyting.val_bot]
  · have hp := p.sup_mem; rw [mem_canonicalBooleanFilter_iff] at hp
    simpa [p.fst.property, p.snd.property, IdempotentHeyting.val_sup] using hp

private lemma nimp_sq_eq (a b : A) : (a ^ 2 ⇨ b) ^ 2 = (a ^ 2 ⇨ b ^ 2) ^ 2 := by
  refine le_antisymm (sq_le_sq_of_sq_le ?_) (pow_mono (himp_eq_top_iff.mp <| by
    rw [← top_le_iff]
    exact (himp_eq_top_iff.mpr <| CommResiduatedLattice.mul_le_iff_le_himp.mp
      ((CommResiduatedLattice.mul_himp_le (a ^ 2) (b ^ 2)).trans (sq_le_self b))).ge) 2)
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc a ^ 2 * (a ^ 2 ⇨ b) ^ 2 = (a ^ 2) ^ 2 * (a ^ 2 ⇨ b) ^ 2 := by rw [sq_idem]
    _ = (a ^ 2 * (a ^ 2 ⇨ b)) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ b ^ 2 := pow_mono (CommResiduatedLattice.mul_himp_le (a ^ 2) b) 2

private lemma nimp_sq_eq_right (a b : A) :
    (a ⇨ b) ^ 2 = (a ^ 2 ⇨ b ^ 2) ^ 2 * ((sneg b) ^ 2 ⇨ (sneg a) ^ 2) ^ 2 := by
  rw [himp_eq_nimp_inf, nimp_eq, nimp_eq, inf_sq_eq_sq_mul_sq, nimp_sq_eq,
    nimp_sq_eq (sneg b) (sneg a)]

variable (A) in
/-- Sendlewski–Busaniche–Cignoli canonical representation isomorphism between any Nelson
lattice `A` and the twist-structure over its skeleton Heyting algebra and canonical Boolean
filter. -/
noncomputable def canonicalEquiv :
    NelsonEquiv A (NelsonTwist (canonicalBooleanFilter A)) where
  toFun a := ⟨⟨a ^ 2, sq_idem a⟩, ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩,
    by exact canonical_disjoint a, by exact canonical_sup_mem a⟩
  invFun p := Classical.choose (canonical_inv_spec p).exists
  left_inv a := by
    have h := Classical.choose_spec (canonical_inv_spec ⟨⟨a ^ 2, sq_idem a⟩,
      ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩, canonical_disjoint a, canonical_sup_mem a⟩).exists
    exact eq_of_sq_eq_of_sneg_sq_eq (h.1.trans (sq_idem a)) (h.2.trans (sq_idem (sneg a)))
  right_inv p := by
    have h := Classical.choose_spec (canonical_inv_spec p).exists
    exact ext (IdempotentHeyting.ext (h.1.trans p.fst.property))
      (IdempotentHeyting.ext (h.2.trans p.snd.property))
  map_sup' a b := ext
    (IdempotentHeyting.ext (by simp [sup_sq_eq_sq_sup_sq]))
    (IdempotentHeyting.ext (by simp [sneg_sup, inf_sq_eq_sq_mul_sq]))
  map_inf' a b := ext
    (IdempotentHeyting.ext (by simp [inf_sq_eq_sq_mul_sq]))
    (IdempotentHeyting.ext (by simp [sneg_inf, sup_sq_eq_sq_sup_sq]))
  map_mul' a b := ext
    (IdempotentHeyting.ext (by simp [mul_sq_eq_inf_sq, inf_sq_eq_sq_mul_sq]))
    (IdempotentHeyting.ext (by
      change (sneg (a * b)) ^ 2 =
        ((a ^ 2 ⇨ (sneg b) ^ 2) ^ 2) * ((b ^ 2 ⇨ (sneg a) ^ 2) ^ 2)
      rw [mul_eq_sneg_himp_sneg, sneg_sneg, nimp_sq_eq_right, sneg_sneg]))
  map_himp' a b := ext
    (IdempotentHeyting.ext (by
      change (a ⇨ b) ^ 2 = (a ^ 2 ⇨ b ^ 2) ^ 2 * ((sneg b) ^ 2 ⇨ (sneg a) ^ 2) ^ 2
      rw [nimp_sq_eq_right]))
    (IdempotentHeyting.ext (by
      change (sneg (a ⇨ b)) ^ 2 = a ^ 2 * (sneg b) ^ 2
      rw [himp_eq_sneg_mul_sneg, sneg_sneg, mul_sq_eq_inf_sq, inf_sq_eq_sq_mul_sq]))
  map_bot' := ext
    (IdempotentHeyting.ext (by simp [sq]))
    (IdempotentHeyting.ext (by simp))

@[simp, grind =] lemma fst_canonicalEquiv (a : A) :
    (canonicalEquiv A a).fst = ⟨a ^ 2, sq_idem a⟩ := by rfl

@[simp, grind =] lemma snd_canonicalEquiv (a : A) :
    (canonicalEquiv A a).snd = ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩ := by rfl

lemma canonicalEquiv_apply (a : A) : (canonicalEquiv A a).fst.val = a ^ 2 ∧
    (canonicalEquiv A a).snd.val = (sneg a) ^ 2 := ⟨rfl, rfl⟩

@[simp, grind =] lemma canonicalEquiv_symm_fst_sq (p : NelsonTwist (canonicalBooleanFilter A)) :
    ((canonicalEquiv A).symm p) ^ 2 = p.fst.val := by
  have h := congr_arg (fun q : NelsonTwist (canonicalBooleanFilter A) ↦ q.fst.val)
    ((canonicalEquiv A).apply_symm_apply p)
  rwa [fst_canonicalEquiv] at h

@[simp, grind =] lemma canonicalEquiv_symm_sneg_sq (p : NelsonTwist (canonicalBooleanFilter A)) :
    (sneg ((canonicalEquiv A).symm p)) ^ 2 = p.snd.val := by
  have h := congr_arg (fun q : NelsonTwist (canonicalBooleanFilter A) ↦ q.snd.val)
    ((canonicalEquiv A).apply_symm_apply p)
  rwa [snd_canonicalEquiv] at h
end Canonical
section HeytingAndUniqueness
variable {H : Type*} [HeytingAlgebra H] (F : BooleanFilter H)
/-- Canonical order (hence Heyting) isomorphism between `H` and the idempotent skeleton
`IdempotentHeyting (NelsonTwist F)`. -/
def heytingEquiv : H ≃o IdempotentHeyting (NelsonTwist F) where
  toFun x := ⟨⟨x, xᶜ, inf_compl_self x, F.sup_compl_mem x⟩, ext (fst_sq _) (snd_sq _)⟩
  invFun u := u.val.fst; left_inv _ := rfl
  right_inv u := IdempotentHeyting.ext (ext rfl (by
    have h := congr_arg (fun a : NelsonTwist F ↦ a.snd) u.property; rwa [snd_sq] at h))
  map_rel_iff' {x y} := by
    change ((⟨⟨x, xᶜ, inf_compl_self x, F.sup_compl_mem x⟩, ext (fst_sq _) (snd_sq _)⟩ :
        IdempotentHeyting (NelsonTwist F)) ≤
      ⟨⟨y, yᶜ, inf_compl_self y, F.sup_compl_mem y⟩, ext (fst_sq _) (snd_sq _)⟩) ↔ x ≤ y
    rw [IdempotentHeyting.le_def, le_def]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, compl_le_compl h⟩⟩

@[simp, grind =] lemma fst_val_heytingEquiv (x : H) : (heytingEquiv F x).val.fst = x := by rfl

@[simp, grind =] lemma snd_val_heytingEquiv (x : H) : (heytingEquiv F x).val.snd = xᶜ := by rfl

@[simp, grind =] lemma heytingEquiv_symm_apply (u : IdempotentHeyting (NelsonTwist F)) :
    (heytingEquiv F).symm u = u.val.fst := by rfl

lemma heytingEquiv_apply (x : H) :
    (heytingEquiv F x).val = ⟨x, xᶜ, inf_compl_self x, F.sup_compl_mem x⟩ := by rfl

/-- Under `heytingEquiv F`, an element `x : H` lies in `F` iff its image belongs to the canonical
Boolean filter of `NelsonTwist F`. -/
theorem heytingEquiv_mem_canonical_iff (x : H) :
    heytingEquiv F x ∈ canonicalBooleanFilter (NelsonTwist F) ↔ x ∈ F := by
  rw [mem_canonicalBooleanFilter_iff, mem_canonicalFilter_iff]
  refine ⟨?_, fun hx ↦ ⟨⟨x, ⊥, inf_bot_eq x, by simpa using hx⟩, ext (by simp) (by simp)⟩⟩
  rintro ⟨a, ha⟩
  have hfst := congr_arg (fun p : NelsonTwist F ↦ p.fst) ha
  rw [fst_val_heytingEquiv, fst_sq, fst_sup, fst_sneg] at hfst; exact hfst ▸ a.sup_mem
variable {F}
/-- Order/Heyting isomorphism `H ≃o IdempotentHeyting A` induced by a `NelsonEquiv`
`e : NelsonEquiv A (NelsonTwist F)`. -/
def inducedHeytingIso {A : Type*} [NelsonLattice A] (e : NelsonEquiv A (NelsonTwist F)) :
    H ≃o IdempotentHeyting A :=
  (heytingEquiv F).trans
    { toFun := e.symm.toNelsonHom.idempotentHeytingHom
      invFun := e.toNelsonHom.idempotentHeytingHom
      left_inv := fun u ↦ IdempotentHeyting.ext (e.apply_symm_apply u.val)
      right_inv := fun v ↦ IdempotentHeyting.ext (e.symm_apply_apply v.val)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change (e.symm.toNelsonHom.idempotentHeytingHom u₁).val ≤
            (e.symm.toNelsonHom.idempotentHeytingHom u₂).val ↔ u₁ ≤ u₂
        rw [NelsonHom.val_idempotentHeytingHom, NelsonHom.val_idempotentHeytingHom,
          IdempotentHeyting.le_def]; exact e.symm.map_le_map_iff }

@[simp] lemma inducedHeytingIso_apply {A : Type*} [NelsonLattice A]
    (e : NelsonEquiv A (NelsonTwist F)) (x : H) :
    (inducedHeytingIso e x).val = e.symm (heytingEquiv F x).val := by rfl

/-- Sendlewski–Busaniche–Cignoli uniqueness theorem: any representation
`e : NelsonEquiv A (NelsonTwist F)` induces a Heyting isomorphism `H ≃o IdempotentHeyting A`
carrying `F` onto `canonicalBooleanFilter A`. -/
theorem unique_heyting_and_filter {A : Type*} [NelsonLattice A]
    (e : NelsonEquiv A (NelsonTwist F)) :
    ∃ φ : H ≃o IdempotentHeyting A,
      (∀ x y : H, φ (x ⇨ y) = φ x ⇨ φ y) ∧
        ∀ x : H, φ x ∈ canonicalBooleanFilter A ↔ x ∈ F := by
  refine ⟨inducedHeytingIso e, fun x y ↦ map_himp (inducedHeytingIso e) x y, fun x ↦ ?_⟩
  rw [← heytingEquiv_mem_canonical_iff F x]
  refine ⟨fun hx ↦ ?_,
    fun hx ↦ e.symm.toNelsonHom.idempotentHeytingHom_mem_canonicalBooleanFilter hx⟩
  have h := e.toNelsonHom.idempotentHeytingHom_mem_canonicalBooleanFilter hx
  have heq : e.toNelsonHom.idempotentHeytingHom (inducedHeytingIso e x) = heytingEquiv F x :=
    IdempotentHeyting.ext (e.apply_symm_apply _)
  rwa [heq] at h
end HeytingAndUniqueness
end Representation
section OdintsovSubalgebra
variable {H : Type*} [HeytingAlgebra H]
private lemma subalgebraFilter_inf_mem (S : NelsonSubalgebra (NelsonTwist (fullBooleanFilter H)))
    {u v : H} (hu : ∃ a ∈ S, a.fst ⊔ a.snd = u) (hv : ∃ b ∈ S, b.fst ⊔ b.snd = v) :
    ∃ c ∈ S, c.fst ⊔ c.snd = u ⊓ v := by
  rcases hu with ⟨a, ha, hau⟩; rcases hv with ⟨b, hb, hbv⟩
  refine ⟨(a ⊔ FLewAlgebra.sneg a) ⊓ (b ⊔ FLewAlgebra.sneg b),
    S.inf_mem (S.sup_mem ha (S.sneg_mem ha)) (S.sup_mem hb (S.sneg_mem hb)), ?_⟩
  simp only [fst_inf, fst_sup, fst_sneg, snd_inf, snd_sup, snd_sneg]
  rw [hau, hbv, inf_comm a.snd a.fst, a.disjoint, inf_comm b.snd b.fst, b.disjoint,
    sup_idem, sup_bot_eq]

private lemma subalgebraFilter_upward (S : NelsonSubalgebra (NelsonTwist (fullBooleanFilter H)))
    (hsurj : ∀ x : H, ∃ a ∈ S, a.fst = x) {u v : H} (huv : u ≤ v)
    (hu : ∃ a ∈ S, a.fst ⊔ a.snd = u) : ∃ c ∈ S, c.fst ⊔ c.snd = v := by
  rcases hu with ⟨a, ha, hau⟩; obtain ⟨b, hb, hbfst⟩ := hsurj v
  refine ⟨b ^ 2 ⊔ (a ⊔ FLewAlgebra.sneg a),
    S.sup_mem (by rw [sq]; exact S.mul_mem hb hb) (S.sup_mem ha (S.sneg_mem ha)), ?_⟩
  simp only [fst_sup, fst_sq, fst_sneg, snd_sup, snd_sq, snd_sneg, hbfst]
  rw [inf_comm a.snd a.fst, a.disjoint, inf_bot_eq, sup_bot_eq, hau, sup_eq_left.mpr huv]
section
variable (S : NelsonSubalgebra (NelsonTwist (fullBooleanFilter H)))
  (hsurj : ∀ x : H, ∃ a ∈ S, a.fst = x)
/-- Boolean filter on `H` associated to a subalgebra `S` of `NelsonTwist (fullBooleanFilter H)`
whose first projection surjects onto `H`. -/
def subalgebraFilter : BooleanFilter H where
  toPFilter := (IsPFilter.of_def (F := {u : H | ∃ a ∈ S, a.fst ⊔ a.snd = u})
    ⟨⊤, ⟨⊤, S.top_mem, by simp⟩⟩
    (fun u hu v hv ↦ ⟨u ⊓ v, by exact subalgebraFilter_inf_mem S hu hv, inf_le_left,
      inf_le_right⟩)
    (fun {u v} huv hu ↦ by exact subalgebraFilter_upward S hsurj huv hu)).toPFilter
  isBoolean' := isBooleanFilter_iff_sup_compl_mem.mpr fun x ↦ by
    obtain ⟨b, hb, hbfst⟩ := hsurj x
    exact ⟨b ^ 2, by rw [sq]; exact S.mul_mem hb hb, by simp [hbfst]⟩

include hsurj in
@[simp, grind =] lemma mem_subalgebraFilter_iff {u : H} :
    u ∈ subalgebraFilter S hsurj ↔ ∃ a ∈ S, a.fst ⊔ a.snd = u := by rfl

include hsurj in
/-- Odintsov's subalgebra theorem: any subalgebra `S` of `NelsonTwist (fullBooleanFilter H)` with
surjective first projection coincides with `{a | a.fst ⊔ a.snd ∈ subalgebraFilter S hsurj}`. -/
theorem coe_subalgebra_eq_twist : (S : Set (NelsonTwist (fullBooleanFilter H))) =
    {a | a.fst ⊔ a.snd ∈ subalgebraFilter S hsurj} := by
  ext a; refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨c, hc, hca⟩ ↦ ?_⟩
  change c.fst ⊔ c.snd = a.fst ⊔ a.snd at hca
  obtain ⟨x, hx, hxf⟩ := hsurj a.fst; obtain ⟨y, hy, hyf⟩ := hsurj a.snd
  let d : NelsonTwist (fullBooleanFilter H) :=
    (x ^ 2 ⊔ FLewAlgebra.sneg (c ⊔ FLewAlgebra.sneg c)) ⊓ FLewAlgebra.sneg (y ^ 2)
  have hd_mem : d ∈ S := S.inf_mem (S.sup_mem (by rw [sq]; exact S.mul_mem hx hx)
    (S.sneg_mem (S.sup_mem hc (S.sneg_mem hc)))) (S.sneg_mem (by rw [sq]; exact S.mul_mem hy hy))
  have hd_eq : d = a := ext (by
    dsimp only [d]; simp only [fst_inf, fst_sup, fst_sq, fst_sneg, snd_sup, snd_sneg, snd_sq,
      hxf, hyf, inf_comm c.snd c.fst, c.disjoint, sup_bot_eq, inf_eq_left.mpr a.fst_le_compl_snd])
    (by dsimp only [d]; simp only [snd_inf, snd_sup, snd_sq, snd_sneg, fst_sup, fst_sneg, fst_sq,
          hxf, hyf, hca]
        rw [inf_sup_left, compl_inf_self, bot_sup_eq, sup_eq_right.mpr inf_le_right])
  rwa [hd_eq] at hd_mem

/-- Canonical Nelson equivalence `S ≃ NelsonTwist (subalgebraFilter S hsurj)` for a subalgebra
`S` with surjective first projection. -/
def subalgebraEquiv : NelsonEquiv S (NelsonTwist (subalgebraFilter S hsurj)) where
  toFun a := ⟨a.val.fst, a.val.snd, a.val.disjoint, ⟨a.val, a.property, rfl⟩⟩
  invFun b := ⟨⟨b.fst, b.snd, b.disjoint, BooleanFilter.mem_top _⟩,
    (coe_subalgebra_eq_twist S hsurj).symm.subset b.sup_mem⟩
  left_inv a := Subtype.ext (ext rfl rfl); right_inv b := ext rfl rfl
  map_sup' _ _ := ext (by simp [NelsonSubalgebra.val_sup]) (by simp [NelsonSubalgebra.val_sup])
  map_inf' _ _ := ext (by simp [NelsonSubalgebra.val_inf]) (by simp [NelsonSubalgebra.val_inf])
  map_mul' _ _ := ext (by simp [NelsonSubalgebra.val_mul]) (by simp [NelsonSubalgebra.val_mul])
  map_himp' _ _ := ext (by simp [NelsonSubalgebra.val_himp]) (by simp [NelsonSubalgebra.val_himp])
  map_bot' := ext (by simp [NelsonSubalgebra.val_bot]) (by simp [NelsonSubalgebra.val_bot])

include hsurj in @[simp, grind =] lemma fst_subalgebraEquiv (a : S) :
    (subalgebraEquiv S hsurj a).fst = a.val.fst := by rfl

include hsurj in @[simp, grind =] lemma snd_subalgebraEquiv (a : S) :
    (subalgebraEquiv S hsurj a).snd = a.val.snd := by rfl
end
end OdintsovSubalgebra
end NelsonTwist
end Order
