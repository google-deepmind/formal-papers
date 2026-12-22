module

public import PaperLib.Topology.Hyperspace.AttouchWets
public import PaperLib.Topology.Hyperspace.Hausdorff
public import PaperLib.Topology.Hyperspace.NonemptyCloseds

/-!
# Distance, Proximal, Wijsman, and Bounded-Hausdorff Hypertopologies

This module develops, under standard Lean axioms, the general distance topologies
$\tau_{d, \mathcal{S}}^+$, $\tau_{d, \mathcal{S}}^-$, and $\tau_{d, \mathcal{S}}$ and the
upper proximal topology $\mu_{\mathcal{S}}^{++}$ for $\mathcal{S} \subseteq \mathcal{P}(X)$ on
a pseudometric space $X$, together with their induced topologies on `NonemptyCloseds X`,
canonical specializations (`upperWijsman`, `upperAttouchWets`, `upperHausdorffDist`), bridges to
`upperHausdorff` and `attouchWets`, and separation witnesses on `ℝ`.

## References

* Yogesh Agarwal, Varun Jindal, *Set Convergences via bornology*, arXiv:2405.07705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace TopologicalSpace

/-! ### Part 1: Nonempty Subsets `𝒫₀(X)` and Canonical Inclusion from `CL(X)` -/

/-- The hyperspace $\mathcal{P}_0(X)$ of all nonempty subsets of a type $X$. -/
structure NonemptySubsets (X : Type*) where
  /-- The underlying nonempty subset of $X$. -/
  carrier : Set X
  /-- The underlying subset is nonempty. -/
  nonempty' : carrier.Nonempty

namespace NonemptySubsets
section Carrier
variable {X : Type*}

/-- `SetLike` instance identifying each element of `NonemptySubsets X` with its carrier. -/
instance instSetLike : SetLike (NonemptySubsets X) X where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `NonemptySubsets X` induced by subset inclusion. -/
instance instPartialOrder : PartialOrder (NonemptySubsets X) :=
  PartialOrder.ofSetLike (NonemptySubsets X)

@[ext] protected theorem ext {A B : NonemptySubsets X} (h : (A : Set X) = B) : A = B :=
  SetLike.ext' h

@[simp, grind =] theorem coe_mk (s : Set X) (hs : s.Nonempty) :
    ((⟨s, hs⟩ : NonemptySubsets X) : Set X) = s := by rfl

@[simp, grind =] theorem mem_mk {s : Set X} {hs : s.Nonempty} {x : X} :
    x ∈ (⟨s, hs⟩ : NonemptySubsets X) ↔ x ∈ s := Iff.rfl

/-- Every element of `NonemptySubsets X` is nonempty. -/
theorem nonempty (A : NonemptySubsets X) : (A : Set X).Nonempty := A.nonempty'

/-- Every element of `NonemptySubsets X` is unequal to `∅`. -/
theorem coe_ne_empty (A : NonemptySubsets X) : (A : Set X) ≠ ∅ := A.nonempty.ne_empty

/-- Coercion `(↑) : NonemptySubsets X → Set X` is injective. -/
theorem coe_injective : Injective ((↑) : NonemptySubsets X → Set X) := SetLike.coe_injective

/-- Join-semilattice structure on `NonemptySubsets X` given by binary union. -/
instance instSemilatticeSup : SemilatticeSup (NonemptySubsets X) where
  sup A B := ⟨(A : Set X) ∪ B, A.nonempty.mono subset_union_left⟩
  le_sup_left A B := subset_union_left (s := (A : Set X)) (t := (B : Set X))
  le_sup_right A B := subset_union_right (s := (A : Set X)) (t := (B : Set X))
  sup_le _ _ _ hA hB := union_subset hA hB

@[simp, grind =] theorem coe_sup (A B : NonemptySubsets X) :
    ((A ⊔ B : NonemptySubsets X) : Set X) = (A : Set X) ∪ B := by rfl

/-- Top element `Set.univ` of `NonemptySubsets X` when $X$ is nonempty. -/
instance instOrderTop [Nonempty X] : OrderTop (NonemptySubsets X) where
  top := ⟨Set.univ, univ_nonempty⟩
  le_top _ := subset_univ _

@[simp, grind =] theorem coe_top [Nonempty X] :
    ((⊤ : NonemptySubsets X) : Set X) = Set.univ := by rfl

/-- Default element `⊤` of `NonemptySubsets X` when $X$ is nonempty. -/
instance instInhabited [Nonempty X] : Inhabited (NonemptySubsets X) := ⟨⊤⟩

/-- Singleton `{x}` in `NonemptySubsets X`. -/
def singleton (x : X) : NonemptySubsets X := ⟨{x}, singleton_nonempty x⟩

theorem singleton_def (x : X) : singleton x = ⟨{x}, singleton_nonempty x⟩ := by rfl

@[simp, grind =] theorem coe_singleton (x : X) :
    ((singleton x : NonemptySubsets X) : Set X) = {x} := by rfl

@[simp, grind =] theorem mem_singleton {x y : X} : y ∈ singleton x ↔ y = x := by rfl

/-- `NonemptySubsets.singleton` is injective. -/
theorem singleton_injective : Injective (singleton : X → NonemptySubsets X) := fun _ _ h ↦
  Set.singleton_injective (by simpa [coe_singleton] using congr_arg ((↑) : _ → Set X) h)

/-- When $X$ is nontrivial, `NonemptySubsets X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (NonemptySubsets X) :=
  singleton_injective.nontrivial

/-- Lift a nonempty finite set `F : Finset X` to `NonemptySubsets X`. -/
def ofFinite (F : Finset X) (hF : F.Nonempty) : NonemptySubsets X :=
  ⟨(F : Set X), Finset.coe_nonempty.mpr hF⟩

theorem ofFinite_def (F : Finset X) (hF : F.Nonempty) :
    ofFinite F hF = ⟨(F : Set X), Finset.coe_nonempty.mpr hF⟩ := by rfl

@[simp, grind =] theorem coe_ofFinite (F : Finset X) (hF : F.Nonempty) :
    (ofFinite F hF : Set X) = F := by rfl

@[simp, grind =] theorem mem_ofFinite {x : X} {F : Finset X} {hF : F.Nonempty} :
    x ∈ ofFinite F hF ↔ x ∈ F := by rfl

end Carrier
end NonemptySubsets

namespace NonemptyCloseds
section ToNonemptySubsets
variable {X : Type*} [TopologicalSpace X]

/-- Canonical injection `NonemptyCloseds X → NonemptySubsets X` forgetting closedness. -/
def toNonemptySubsets (A : NonemptyCloseds X) : NonemptySubsets X := ⟨(A : Set X), A.nonempty⟩

theorem toNonemptySubsets_def (A : NonemptyCloseds X) :
    A.toNonemptySubsets = ⟨(A : Set X), A.nonempty⟩ := by rfl

@[simp, grind =] theorem coe_toNonemptySubsets (A : NonemptyCloseds X) :
    (A.toNonemptySubsets : Set X) = A := by rfl

@[simp, grind =] theorem mem_toNonemptySubsets {x : X} {A : NonemptyCloseds X} :
    x ∈ A.toNonemptySubsets ↔ x ∈ A := by rfl

/-- `NonemptyCloseds.toNonemptySubsets` is injective. -/
theorem toNonemptySubsets_injective :
    Injective (toNonemptySubsets : NonemptyCloseds X → NonemptySubsets X) := fun _ _ h ↦
  NonemptyCloseds.ext (by simpa [coe_toNonemptySubsets] using congr_arg ((↑) : _ → Set X) h)

@[simp, grind =] theorem toNonemptySubsets_inj {A B : NonemptyCloseds X} :
    A.toNonemptySubsets = B.toNonemptySubsets ↔ A = B := toNonemptySubsets_injective.eq_iff

end ToNonemptySubsets
end NonemptyCloseds

/-! ### Part 2: Upper, Lower, and Two-Sided Distance Topologies on `𝒫₀(X)` -/

namespace NonemptySubsets
section Helpers

private lemma biUnion_mem_of_union {X : Type*} {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) (F : Finset (Set X)) (hF : ∀ S ∈ F, S ∈ 𝒮) :
    ∃ T ∈ 𝒮, ∀ S ∈ F, S ⊆ T := by
  classical
  induction F using Finset.induction with
  | empty => exact let ⟨S₀, hS₀⟩ := hne; ⟨S₀, hS₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert S F _ ih =>
    obtain ⟨T, hT, hFT⟩ := ih fun T' hT' ↦ hF T' (Finset.mem_insert_of_mem hT')
    exact ⟨S ∪ T, hun S (hF S (Finset.mem_insert_self S F)) T hT, fun T' hT' ↦
      (Finset.mem_insert.mp hT').elim (· ▸ subset_union_left)
        fun h ↦ (hFT T' h).trans subset_union_right⟩

private lemma eventually_finset_mem {ι α : Type*} {L : Filter ι} (F : Finset α)
    {p : α → ι → Prop} (h : ∀ a ∈ F, ∀ᶠ i in L, p a i) : ∀ᶠ i in L, ∀ a ∈ F, p a i := by
  classical
  induction F using Finset.induction with
  | empty => exact Eventually.of_forall fun _ _ ha ↦ (Finset.notMem_empty _ ha).elim
  | @insert a F _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a F),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with i hai hFi b hb
    exact (Finset.mem_insert.mp hb).elim (· ▸ hai) (hFi b)

@[instance_reducible]
private noncomputable def distTopOf {X : Type*}
    (d : NonemptySubsets X → NonemptySubsets X → X → ℝ)
    (_ : ∀ A B C x, d A C x = d A B x + d B C x) (𝒮 : Set (Set X)) :
    TopologicalSpace (NonemptySubsets X) where
  IsOpen U := ∀ A ∈ U, ∃ (F : Finset (Set X)) (ε : ℝ),
    (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S, d A C x < ε} ⊆ U
  isOpen_univ _ _ := ⟨∅, 1, fun _ h ↦ (Finset.notMem_empty _ h).elim, zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV A hA := by
    classical
    obtain ⟨F₁, ε₁, hF₁, hε₁, hU₁⟩ := hU A hA.1; obtain ⟨F₂, ε₂, hF₂, hε₂, hV₂⟩ := hV A hA.2
    exact ⟨F₁ ∪ F₂, min ε₁ ε₂, fun S hS ↦ (Finset.mem_union.mp hS).elim (hF₁ S) (hF₂ S),
      lt_min hε₁ hε₂, fun C hC ↦ ⟨hU₁ fun S hS x hx ↦ (hC S (Finset.mem_union_left F₂ hS)
        x hx).trans_le (min_le_left _ _), hV₂ fun S hS x hx ↦ (hC S
        (Finset.mem_union_right F₁ hS) x hx).trans_le (min_le_right _ _)⟩⟩
  isOpen_sUnion s hs A hA := let ⟨U, hUs, hAU⟩ := hA; let ⟨F, ε, hF, hε, hU⟩ := hs U hUs A hAU
    ⟨F, ε, hF, hε, hU.trans (subset_sUnion_of_mem hUs)⟩

private lemma distTopOf_anti {X : Type*} {d : NonemptySubsets X → NonemptySubsets X → X → ℝ}
    {hd_add : ∀ A B C x, d A C x = d A B x + d B C x} {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    distTopOf d hd_add 𝒮₂ ≤ distTopOf d hd_add 𝒮₁ := fun _ hU A hA ↦
  let ⟨F, ε, hF, hε, hsub⟩ := hU A hA; ⟨F, ε, fun S hS ↦ h (hF S hS), hε, hsub⟩

private lemma mem_nhds_distTopOf_iff {X : Type*}
    {d : NonemptySubsets X → NonemptySubsets X → X → ℝ}
    (hd_self : ∀ A x, d A A x = 0) (hd_add : ∀ A B C x, d A C x = d A B x + d B C x)
    {𝒮 : Set (Set X)} {A : NonemptySubsets X} {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (distTopOf d hd_add 𝒮) A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧
        {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S, d A C x < ε} ⊆ N :=
  ⟨fun hN ↦ let ⟨_, hUN, hUo, hAU⟩ := (@_root_.mem_nhds_iff _ (distTopOf d hd_add 𝒮) A N).mp hN
      let ⟨F, ε, hF, hε, hsub⟩ := hUo A hAU; ⟨F, ε, hF, hε, hsub.trans hUN⟩,
    fun ⟨F, ε, hF, hε, hsub⟩ ↦ (@_root_.mem_nhds_iff _ (distTopOf d hd_add 𝒮) A N).mpr
      ⟨{C | ∃ t < ε, ∀ S ∈ F, ∀ x ∈ S, d A C x ≤ t},
        fun _ ⟨_, ht, hCt⟩ ↦ hsub fun S hS x hx ↦ (hCt S hS x hx).trans_lt ht,
        fun C ⟨t, ht, hCt⟩ ↦ ⟨F, (ε - t) / 2, hF, half_pos (sub_pos.mpr ht), fun D hD ↦
          ⟨t + (ε - t) / 2, by linarith, fun S hS x hx ↦ by
            rw [hd_add A C D x]; linarith [hCt S hS x hx, hD S hS x hx]⟩⟩,
        ⟨0, hε, fun _ _ x _ ↦ by rw [hd_self A x]⟩⟩⟩

private lemma mem_nhds_distTopOf_iff_single {X : Type*}
    {d : NonemptySubsets X → NonemptySubsets X → X → ℝ}
    (hd_self : ∀ A x, d A A x = 0) (hd_add : ∀ A B C x, d A C x = d A B x + d B C x)
    {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty) (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮)
    {A : NonemptySubsets X} {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (distTopOf d hd_add 𝒮) A ↔
      ∃ S ∈ 𝒮, ∃ ε > 0, {C : NonemptySubsets X | ∀ x ∈ S, d A C x < ε} ⊆ N := by
  rw [mem_nhds_distTopOf_iff hd_self hd_add]
  exact ⟨fun ⟨F, ε, hF, hε, hsub⟩ ↦ let ⟨T, hT, hFT⟩ := biUnion_mem_of_union hne hun F hF
      ⟨T, hT, ε, hε, fun _ hC ↦ hsub fun S hS x hx ↦ hC x (hFT S hS hx)⟩,
    fun ⟨S, hS, ε, hε, hsub⟩ ↦ ⟨{S}, ε, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, hε,
      fun _ hC ↦ hsub fun x hx ↦ hC S (Finset.mem_singleton_self S) x hx⟩⟩

private lemma tendsto_distTopOf_iff {ι X : Type*} {L : Filter ι}
    {d : NonemptySubsets X → NonemptySubsets X → X → ℝ}
    (hd_self : ∀ A x, d A A x = 0) (hd_add : ∀ A B C x, d A C x = d A B x + d B C x)
    {𝒮 : Set (Set X)} {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (distTopOf d hd_add 𝒮) A) ↔
      ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S, d A (f i) x < ε := by
  rw [tendsto_def]
  exact ⟨fun h S hS ε hε ↦ h {C : NonemptySubsets X | ∀ x ∈ S, d A C x < ε}
      ((mem_nhds_distTopOf_iff hd_self hd_add).mpr ⟨{S}, ε,
        fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, hε,
        fun _ hC x hx ↦ hC S (Finset.mem_singleton_self S) x hx⟩),
    fun h N hN ↦ let ⟨F, ε, hF, hε, hsub⟩ := (mem_nhds_distTopOf_iff hd_self hd_add).mp hN
      (eventually_finset_mem F fun S hS ↦ h S (hF S hS) ε hε).mono fun _ hi ↦ hsub hi⟩

end Helpers

section DistanceTopologies
variable {X : Type*} [PseudoMetricSpace X]

/-- The **upper $\mathcal{S}$-distance topology** $\tau_{d, \mathcal{S}}^+$ on
`NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def upperDistTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  distTopOf (fun A C x ↦ Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X))
    (fun _ _ _ _ ↦ by ring) 𝒮

theorem isOpen_upperDistTopology_iff {𝒮 : Set (Set X)} {U : Set (NonemptySubsets X)} :
    IsOpen[upperDistTopology 𝒮] U ↔ ∀ A ∈ U, ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S,
        Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X) < ε} ⊆ U := by rfl

theorem mem_nhds_upperDistTopology_iff {𝒮 : Set (Set X)} {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (upperDistTopology 𝒮) A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S,
        Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X) < ε} ⊆ N :=
  mem_nhds_distTopOf_iff (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring)

theorem mem_nhds_upperDistTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (upperDistTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0, {C : NonemptySubsets X | ∀ x ∈ S,
      Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X) < ε} ⊆ N :=
  mem_nhds_distTopOf_iff_single (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring) hne hun

theorem tendsto_upperDistTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (upperDistTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      Metric.infDist x (A : Set X) - Metric.infDist x (f i : Set X) < ε :=
  tendsto_distTopOf_iff (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring)

theorem upperDistTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperDistTopology 𝒮₂ ≤ upperDistTopology 𝒮₁ := distTopOf_anti h

/-- The **lower $\mathcal{S}$-distance topology** $\tau_{d, \mathcal{S}}^-$ on
`NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def lowerDistTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  distTopOf (fun A C x ↦ Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X))
    (fun _ _ _ _ ↦ by ring) 𝒮

theorem isOpen_lowerDistTopology_iff {𝒮 : Set (Set X)} {U : Set (NonemptySubsets X)} :
    IsOpen[lowerDistTopology 𝒮] U ↔ ∀ A ∈ U, ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S,
        Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X) < ε} ⊆ U := by rfl

theorem mem_nhds_lowerDistTopology_iff {𝒮 : Set (Set X)} {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (lowerDistTopology 𝒮) A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S,
        Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X) < ε} ⊆ N :=
  mem_nhds_distTopOf_iff (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring)

theorem mem_nhds_lowerDistTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (lowerDistTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0, {C : NonemptySubsets X | ∀ x ∈ S,
      Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X) < ε} ⊆ N :=
  mem_nhds_distTopOf_iff_single (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring) hne hun

theorem tendsto_lowerDistTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (lowerDistTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      Metric.infDist x (f i : Set X) - Metric.infDist x (A : Set X) < ε :=
  tendsto_distTopOf_iff (fun _ _ ↦ sub_self _) (fun _ _ _ _ ↦ by ring)

theorem lowerDistTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    lowerDistTopology 𝒮₂ ≤ lowerDistTopology 𝒮₁ := distTopOf_anti h

/-- The **two-sided $\mathcal{S}$-distance topology** $\tau_{d, \mathcal{S}}$ on
`NonemptySubsets X`. -/
@[instance_reducible]
noncomputable def distTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  upperDistTopology 𝒮 ⊓ lowerDistTopology 𝒮

theorem distTopology_def (𝒮 : Set (Set X)) :
    distTopology 𝒮 = upperDistTopology 𝒮 ⊓ lowerDistTopology 𝒮 := by rfl

theorem mem_nhds_distTopology_iff {𝒮 : Set (Set X)} {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (distTopology 𝒮) A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptySubsets X | ∀ S ∈ F, ∀ x ∈ S,
        |Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X)| < ε} ⊆ N := by
  rw [distTopology_def, @nhds_inf _ (upperDistTopology 𝒮) (lowerDistTopology 𝒮)]
  refine ⟨fun hN ↦ ?_, fun ⟨F, ε, hF, hε, hsub⟩ ↦ Filter.mem_of_superset (Filter.inter_mem
      (Filter.mem_inf_of_left (mem_nhds_upperDistTopology_iff.mpr ⟨F, ε, hF, hε, Subset.rfl⟩))
      (Filter.mem_inf_of_right (mem_nhds_lowerDistTopology_iff.mpr ⟨F, ε, hF, hε, Subset.rfl⟩)))
      fun _ ⟨h₁, h₂⟩ ↦ hsub fun S hS x hx ↦ abs_sub_lt_iff.mpr ⟨h₁ S hS x hx, h₂ S hS x hx⟩⟩
  obtain ⟨N₁, hN₁, N₂, hN₂, rfl⟩ := Filter.mem_inf_iff.mp hN
  obtain ⟨F₁, ε₁, hF₁, hε₁, h₁⟩ := mem_nhds_upperDistTopology_iff.mp hN₁
  obtain ⟨F₂, ε₂, hF₂, hε₂, h₂⟩ := mem_nhds_lowerDistTopology_iff.mp hN₂; classical
  exact ⟨F₁ ∪ F₂, min ε₁ ε₂, fun S hS ↦ (Finset.mem_union.mp hS).elim (hF₁ S) (hF₂ S),
    lt_min hε₁ hε₂, fun C hC ↦ ⟨h₁ fun S hS x hx ↦ ((le_abs_self _).trans_lt
      (hC S (Finset.mem_union_left F₂ hS) x hx)).trans_le (min_le_left _ _),
    h₂ fun S hS x hx ↦ by
      have hlt := (hC S (Finset.mem_union_right F₁ hS) x hx).trans_le (min_le_right _ _)
      rw [abs_sub_comm] at hlt; exact (le_abs_self _).trans_lt hlt⟩⟩

theorem mem_nhds_distTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} :
    N ∈ @nhds _ (distTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0, {C : NonemptySubsets X | ∀ x ∈ S,
      |Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X)| < ε} ⊆ N := by
  rw [mem_nhds_distTopology_iff]
  exact ⟨fun ⟨F, ε, hF, hε, hsub⟩ ↦ let ⟨T, hT, hFT⟩ := biUnion_mem_of_union hne hun F hF
      ⟨T, hT, ε, hε, fun _ hC ↦ hsub fun S hS x hx ↦ hC x (hFT S hS hx)⟩,
    fun ⟨S, hS, ε, hε, hsub⟩ ↦ ⟨{S}, ε, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, hε,
      fun _ hC ↦ hsub fun x hx ↦ hC S (Finset.mem_singleton_self S) x hx⟩⟩

theorem tendsto_distTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (distTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      |Metric.infDist x (A : Set X) - Metric.infDist x (f i : Set X)| < ε := by
  rw [distTopology_def, @nhds_inf _ (upperDistTopology 𝒮) (lowerDistTopology 𝒮),
    Filter.tendsto_inf, tendsto_upperDistTopology_iff, tendsto_lowerDistTopology_iff]
  exact ⟨fun ⟨hu, hl⟩ S hS ε hε ↦ (hu S hS ε hε).and (hl S hS ε hε) |>.mono fun _ ⟨h₁, h₂⟩ x hx ↦
      abs_sub_lt_iff.mpr ⟨h₁ x hx, h₂ x hx⟩,
    fun h ↦ ⟨fun S hS ε hε ↦ (h S hS ε hε).mono fun _ hi x hx ↦ (abs_sub_lt_iff.mp (hi x hx)).1,
      fun S hS ε hε ↦ (h S hS ε hε).mono fun _ hi x hx ↦ (abs_sub_lt_iff.mp (hi x hx)).2⟩⟩

theorem distTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    distTopology 𝒮₂ ≤ distTopology 𝒮₁ :=
  inf_le_inf (upperDistTopology_anti h) (lowerDistTopology_anti h)

/-- Equivalence of `upperDistTopology` generated by nonempty finite subsets and by singletons. -/
theorem upperDistTopology_finite_eq_singleton :
    upperDistTopology {S : Set X | S.Nonempty ∧ S.Finite} =
      upperDistTopology {S : Set X | ∃ x : X, S = {x}} := by
  refine le_antisymm (upperDistTopology_anti fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨singleton_nonempty x,
    finite_singleton x⟩) fun U hU A hA ↦ ?_
  classical
  obtain ⟨F, ε, hF, hε, hsub⟩ := isOpen_upperDistTopology_iff.mp hU A hA
  have hT : (⋃ S ∈ F, S).Finite := F.finite_toSet.biUnion fun S hS ↦ (hF S hS).2
  exact ⟨hT.toFinset.image fun x ↦ {x}, ε, fun S hS ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hS
    ⟨x, hx.symm⟩, hε, fun C hC ↦ hsub fun S' hS' x hx ↦
      hC {x} (Finset.mem_image_of_mem _ (hT.mem_toFinset.mpr (mem_biUnion hS' hx))) x rfl⟩

end DistanceTopologies

/-! ### Part 3: Upper Proximal Topology `μ_𝒮^{++}` on `𝒫₀(X)` -/

section UpperProximal
variable {X : Type*} [PseudoMetricSpace X]

/-- The proximal miss set $\{A \in \mathcal{P}_0(X) \mid \exists \varepsilon > 0,\,
S \cap A^\varepsilon = \emptyset\}$. -/
def missThickening (S : Set X) : Set (NonemptySubsets X) :=
  {A | ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))}

theorem missThickening_def (S : Set X) : missThickening S =
    {A : NonemptySubsets X | ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))} := by rfl

@[simp, grind =] theorem mem_missThickening_iff {S : Set X} {A : NonemptySubsets X} :
    A ∈ missThickening S ↔ ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X)) := by rfl

@[simp, grind =] theorem missThickening_union (S₁ S₂ : Set X) :
    missThickening (S₁ ∪ S₂) = missThickening S₁ ∩ missThickening S₂ := by
  ext A; simp only [mem_missThickening_iff, mem_inter_iff, disjoint_union_left]
  exact ⟨fun ⟨ε, hε, h₁, h₂⟩ ↦ ⟨⟨ε, hε, h₁⟩, ⟨ε, hε, h₂⟩⟩,
    fun ⟨⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂, h₁.mono_right
      (Metric.thickening_mono (min_le_left _ _) _),
      h₂.mono_right (Metric.thickening_mono (min_le_right _ _) _)⟩⟩

/-- The **upper proximal topology** $\mu_{\mathcal{S}}^{++}$ on `NonemptySubsets X`. -/
@[instance_reducible]
def upperProximalTopology (𝒮 : Set (Set X)) : TopologicalSpace (NonemptySubsets X) :=
  TopologicalSpace.generateFrom {U | ∃ S ∈ 𝒮, U = missThickening S}

theorem upperProximalTopology_def (𝒮 : Set (Set X)) : upperProximalTopology 𝒮 =
    TopologicalSpace.generateFrom {U | ∃ S ∈ 𝒮, U = missThickening S} := by rfl

/-- Basis of finite intersections of `missThickening S` (`S ∈ 𝒮`). -/
def upperProximalBasis (𝒮 : Set (Set X)) : Set (Set (NonemptySubsets X)) :=
  {U | ∃ F : Finset (Set X), (∀ S ∈ F, S ∈ 𝒮) ∧ U = ⋂ S ∈ F, missThickening S}

theorem upperProximalBasis_def (𝒮 : Set (Set X)) : upperProximalBasis 𝒮 =
    {U | ∃ F : Finset (Set X), (∀ S ∈ F, S ∈ 𝒮) ∧ U = ⋂ S ∈ F, missThickening S} := by rfl

@[simp, grind =] theorem mem_upperProximalBasis_iff {𝒮 : Set (Set X)}
    {U : Set (NonemptySubsets X)} : U ∈ upperProximalBasis 𝒮 ↔
      ∃ F : Finset (Set X), (∀ S ∈ F, S ∈ 𝒮) ∧ U = ⋂ S ∈ F, missThickening S := by rfl

theorem isOpen_upperProximal_missThickening {𝒮 : Set (Set X)} {S : Set X} (hS : S ∈ 𝒮) :
    IsOpen[upperProximalTopology 𝒮] (missThickening S) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨S, hS, rfl⟩

/-- `upperProximalBasis 𝒮` is a topological basis for `upperProximalTopology 𝒮`. -/
theorem isTopologicalBasis_upperProximalBasis (𝒮 : Set (Set X)) :
    @IsTopologicalBasis _ (upperProximalTopology 𝒮) (upperProximalBasis 𝒮) := by
  classical
  refine @IsTopologicalBasis.mk _ (upperProximalTopology 𝒮) (upperProximalBasis 𝒮) ?_ ?_ ?_
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ A hA
    refine ⟨⋂ S ∈ F₁ ∪ F₂, missThickening S, ⟨F₁ ∪ F₂, fun S hS ↦
      (Finset.mem_union.mp hS).elim (hF₁ S) (hF₂ S), rfl⟩, ?_, fun C hC ↦ ?_⟩
    · simp only [mem_inter_iff, mem_iInter, Finset.mem_union] at hA ⊢
      exact fun S hS ↦ hS.elim (hA.1 S) (hA.2 S)
    · simp only [mem_inter_iff, mem_iInter, Finset.mem_union] at hC ⊢
      exact ⟨fun S hS ↦ hC S (Or.inl hS), fun S hS ↦ hC S (Or.inr hS)⟩
  · ext A; simp only [mem_sUnion, mem_upperProximalBasis_iff, mem_univ, iff_true]
    exact ⟨Set.univ, ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩, trivial⟩
  · refine le_antisymm ?_ ?_
    · rw [le_generateFrom_iff_subset_isOpen]; rintro _ ⟨F, hF, rfl⟩
      let _ := upperProximalTopology 𝒮
      exact isOpen_biInter_finset fun S hS ↦ isOpen_upperProximal_missThickening (hF S hS)
    · rw [upperProximalTopology_def, le_generateFrom_iff_subset_isOpen]; rintro _ ⟨S, hS, rfl⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨({S} : Finset (Set X)), fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, by simp⟩

theorem mem_nhds_upperProximalTopology_iff {𝒮 : Set (Set X)} {A : NonemptySubsets X}
    {N : Set (NonemptySubsets X)} : N ∈ @nhds _ (upperProximalTopology 𝒮) A ↔
      ∃ F : Finset (Set X), (∀ S ∈ F, S ∈ 𝒮) ∧
        (∀ S ∈ F, ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))) ∧
        (⋂ S ∈ F, missThickening S) ⊆ N := by
  rw [@IsTopologicalBasis.mem_nhds_iff _ (upperProximalTopology 𝒮) _ _ _
    (isTopologicalBasis_upperProximalBasis 𝒮)]
  exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hA, hsub⟩ ↦ ⟨F, hF, by simpa using hA, hsub⟩,
    fun ⟨F, hF, hA, hsub⟩ ↦ ⟨⋂ S ∈ F, missThickening S, ⟨F, hF, rfl⟩, by simpa using hA, hsub⟩⟩

theorem tendsto_upperProximalTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Tendsto f L (@nhds _ (upperProximalTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, (∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))) →
        ∀ᶠ i in L, ∃ δ > 0, Disjoint S (Metric.thickening δ (f i : Set X)) := by
  rw [tendsto_def]
  exact ⟨fun h S hS hA ↦ h _ (@IsOpen.mem_nhds _ (upperProximalTopology 𝒮) _ _
      (isOpen_upperProximal_missThickening hS) hA),
    fun h N hN ↦ let ⟨F, hF, hA, hsub⟩ := mem_nhds_upperProximalTopology_iff.mp hN
      (eventually_finset_mem F fun S hS ↦ h S (hF S hS) (hA S hS)).mono fun _ hi ↦
        hsub (by simpa only [mem_iInter, mem_missThickening_iff] using hi)⟩

theorem upperProximalTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperProximalTopology 𝒮₂ ≤ upperProximalTopology 𝒮₁ := by
  rw [upperProximalTopology_def 𝒮₁, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, rfl⟩; exact isOpen_upperProximal_missThickening (h hS)

/-- `upperDistTopology 𝒮` is always finer than `upperProximalTopology 𝒮`. -/
theorem upperDistTopology_le_upperProximalTopology (𝒮 : Set (Set X)) :
    upperDistTopology 𝒮 ≤ upperProximalTopology 𝒮 := by
  rw [upperProximalTopology_def, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨S, hS, rfl⟩; change IsOpen[upperDistTopology 𝒮] (missThickening S)
  rw [isOpen_upperDistTopology_iff]; rintro A ⟨ε, hε, hdisj⟩
  refine ⟨{S}, ε / 2, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, half_pos hε, fun C hC ↦
    ⟨ε / 2, half_pos hε, disjoint_left.mpr fun x hxS hxC ↦ ?_⟩⟩
  have hxA : ε ≤ Metric.infDist x (A : Set X) := by_contra fun hlt ↦ disjoint_left.mp hdisj hxS
    ((Metric.mem_thickening_iff_infDist_lt A.nonempty).mpr (not_le.mp hlt))
  linarith [hC S (Finset.mem_singleton_self S) x hxS,
    (Metric.mem_thickening_iff_infDist_lt C.nonempty).mp hxC]

end UpperProximal
end NonemptySubsets

/-! ### Part 4: Induced Topologies, Specializations, and Bridges on `CL(X)` -/

namespace NonemptyCloseds
section InducedTopologies
variable {X : Type*} [PseudoMetricSpace X]

private lemma mem_nhds_induced_dist_iff {t : TopologicalSpace (NonemptySubsets X)}
    {𝒮 : Set (Set X)} {p : NonemptySubsets X → NonemptySubsets X → X → ℝ → Prop}
    (ht : ∀ {A N}, N ∈ @nhds _ t A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C | ∀ S ∈ F, ∀ x ∈ S, p A C x ε} ⊆ N)
    {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (t.induced toNonemptySubsets) A ↔ ∃ (F : Finset (Set X)) (ε : ℝ),
      (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptyCloseds X | ∀ S ∈ F, ∀ x ∈ S,
        p A.toNonemptySubsets C.toNonemptySubsets x ε} ⊆ N := by
  rw [@mem_nhds_induced _ _ t]
  exact ⟨fun ⟨_, hM, hsub⟩ ↦ let ⟨F, ε, hF, hε, hMsub⟩ := ht.mp hM
      ⟨F, ε, hF, hε, fun C hC ↦ hsub (hMsub hC)⟩,
    fun ⟨F, ε, hF, hε, hsub⟩ ↦ ⟨_, ht.mpr ⟨F, ε, hF, hε, Subset.rfl⟩, fun _ hC ↦ hsub hC⟩⟩

private lemma mem_nhds_induced_dist_single_iff {t : TopologicalSpace (NonemptySubsets X)}
    {𝒮 : Set (Set X)} {p : NonemptySubsets X → NonemptySubsets X → X → ℝ → Prop}
    (ht : ∀ {A N}, N ∈ @nhds _ t A ↔ ∃ S ∈ 𝒮, ∃ ε > 0, {C | ∀ x ∈ S, p A C x ε} ⊆ N)
    {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (t.induced toNonemptySubsets) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0,
      {C : NonemptyCloseds X | ∀ x ∈ S, p A.toNonemptySubsets C.toNonemptySubsets x ε} ⊆ N := by
  rw [@mem_nhds_induced _ _ t]
  exact ⟨fun ⟨_, hM, hsub⟩ ↦ let ⟨S, hS, ε, hε, hMsub⟩ := ht.mp hM
      ⟨S, hS, ε, hε, fun C hC ↦ hsub (hMsub hC)⟩,
    fun ⟨S, hS, ε, hε, hsub⟩ ↦ ⟨_, ht.mpr ⟨S, hS, ε, hε, Subset.rfl⟩, fun _ hC ↦ hsub hC⟩⟩

private lemma tendsto_induced_toNonemptySubsets {ι : Type*}
    {t : TopologicalSpace (NonemptySubsets X)} {L : Filter ι} {f : ι → NonemptyCloseds X}
    {A : NonemptyCloseds X} : Tendsto f L (@nhds _ (t.induced toNonemptySubsets) A) ↔
      Tendsto (fun i ↦ (f i).toNonemptySubsets) L (@nhds _ t A.toNonemptySubsets) := by
  rw [@nhds_induced _ _ t, tendsto_comap_iff]; rfl

/-- Induced upper $\mathcal{S}$-distance topology on `NonemptyCloseds X`. -/
@[instance_reducible] noncomputable def upperDistTopology (𝒮 : Set (Set X)) :
    TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.upperDistTopology 𝒮).induced toNonemptySubsets

theorem upperDistTopology_def (𝒮 : Set (Set X)) : upperDistTopology 𝒮 =
    (NonemptySubsets.upperDistTopology 𝒮).induced toNonemptySubsets := by rfl

theorem mem_nhds_upperDistTopology_iff {𝒮 : Set (Set X)} {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (upperDistTopology 𝒮) A ↔
      ∃ (F : Finset (Set X)) (ε : ℝ), (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptyCloseds X |
        ∀ S ∈ F, ∀ x ∈ S, Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X) < ε} ⊆ N :=
  mem_nhds_induced_dist_iff NonemptySubsets.mem_nhds_upperDistTopology_iff

theorem mem_nhds_upperDistTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (upperDistTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0,
      {C : NonemptyCloseds X | ∀ x ∈ S,
        Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X) < ε} ⊆ N :=
  mem_nhds_induced_dist_single_iff (NonemptySubsets.mem_nhds_upperDistTopology_iff_single hne hun)

theorem tendsto_upperDistTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperDistTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      Metric.infDist x (A : Set X) - Metric.infDist x (f i : Set X) < ε :=
  tendsto_induced_toNonemptySubsets.trans NonemptySubsets.tendsto_upperDistTopology_iff

theorem upperDistTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperDistTopology 𝒮₂ ≤ upperDistTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.upperDistTopology_anti h)

/-- Induced lower $\mathcal{S}$-distance topology on `NonemptyCloseds X`. -/
@[instance_reducible] noncomputable def lowerDistTopology (𝒮 : Set (Set X)) :
    TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.lowerDistTopology 𝒮).induced toNonemptySubsets

theorem lowerDistTopology_def (𝒮 : Set (Set X)) : lowerDistTopology 𝒮 =
    (NonemptySubsets.lowerDistTopology 𝒮).induced toNonemptySubsets := by rfl

theorem mem_nhds_lowerDistTopology_iff {𝒮 : Set (Set X)} {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (lowerDistTopology 𝒮) A ↔
      ∃ (F : Finset (Set X)) (ε : ℝ), (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptyCloseds X |
        ∀ S ∈ F, ∀ x ∈ S, Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X) < ε} ⊆ N :=
  mem_nhds_induced_dist_iff NonemptySubsets.mem_nhds_lowerDistTopology_iff

theorem mem_nhds_lowerDistTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (lowerDistTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0,
      {C : NonemptyCloseds X | ∀ x ∈ S,
        Metric.infDist x (C : Set X) - Metric.infDist x (A : Set X) < ε} ⊆ N :=
  mem_nhds_induced_dist_single_iff (NonemptySubsets.mem_nhds_lowerDistTopology_iff_single hne hun)

theorem tendsto_lowerDistTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (lowerDistTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      Metric.infDist x (f i : Set X) - Metric.infDist x (A : Set X) < ε :=
  tendsto_induced_toNonemptySubsets.trans NonemptySubsets.tendsto_lowerDistTopology_iff

theorem lowerDistTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    lowerDistTopology 𝒮₂ ≤ lowerDistTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.lowerDistTopology_anti h)

/-- Induced two-sided $\mathcal{S}$-distance topology on `NonemptyCloseds X`. -/
@[instance_reducible] noncomputable def distTopology (𝒮 : Set (Set X)) :
    TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.distTopology 𝒮).induced toNonemptySubsets

theorem distTopology_def (𝒮 : Set (Set X)) :
    distTopology 𝒮 = (NonemptySubsets.distTopology 𝒮).induced toNonemptySubsets := by rfl

theorem distTopology_eq_inf (𝒮 : Set (Set X)) :
    distTopology 𝒮 = upperDistTopology 𝒮 ⊓ lowerDistTopology 𝒮 := by
  rw [distTopology_def, NonemptySubsets.distTopology_def, induced_inf]; rfl

theorem mem_nhds_distTopology_iff {𝒮 : Set (Set X)} {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (distTopology 𝒮) A ↔
      ∃ (F : Finset (Set X)) (ε : ℝ), (∀ S ∈ F, S ∈ 𝒮) ∧ 0 < ε ∧ {C : NonemptyCloseds X |
        ∀ S ∈ F, ∀ x ∈ S,
          |Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X)| < ε} ⊆ N :=
  mem_nhds_induced_dist_iff NonemptySubsets.mem_nhds_distTopology_iff

theorem mem_nhds_distTopology_iff_single {𝒮 : Set (Set X)} (hne : 𝒮.Nonempty)
    (hun : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∪ S₂ ∈ 𝒮) {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (distTopology 𝒮) A ↔ ∃ S ∈ 𝒮, ∃ ε > 0,
      {C : NonemptyCloseds X | ∀ x ∈ S,
        |Metric.infDist x (A : Set X) - Metric.infDist x (C : Set X)| < ε} ⊆ N :=
  mem_nhds_induced_dist_single_iff (NonemptySubsets.mem_nhds_distTopology_iff_single hne hun)

theorem tendsto_distTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (distTopology 𝒮) A) ↔ ∀ S ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ S,
      |Metric.infDist x (A : Set X) - Metric.infDist x (f i : Set X)| < ε :=
  tendsto_induced_toNonemptySubsets.trans NonemptySubsets.tendsto_distTopology_iff

theorem distTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    distTopology 𝒮₂ ≤ distTopology 𝒮₁ := induced_mono (NonemptySubsets.distTopology_anti h)

/-- Induced upper proximal topology $\mu_{\mathcal{S}}^{++}$ on `NonemptyCloseds X`. -/
@[instance_reducible] def upperProximalTopology (𝒮 : Set (Set X)) :
    TopologicalSpace (NonemptyCloseds X) :=
  (NonemptySubsets.upperProximalTopology 𝒮).induced toNonemptySubsets

theorem upperProximalTopology_def (𝒮 : Set (Set X)) : upperProximalTopology 𝒮 =
    (NonemptySubsets.upperProximalTopology 𝒮).induced toNonemptySubsets := by rfl

theorem isOpen_upperProximal_missThickening {𝒮 : Set (Set X)} {S : Set X} (hS : S ∈ 𝒮) :
    IsOpen[upperProximalTopology 𝒮] {A : NonemptyCloseds X |
      ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))} := by
  rw [upperProximalTopology_def,
    @isOpen_induced_iff _ _ (NonemptySubsets.upperProximalTopology 𝒮)]
  exact ⟨NonemptySubsets.missThickening S,
    NonemptySubsets.isOpen_upperProximal_missThickening hS, rfl⟩

theorem mem_nhds_upperProximalTopology_iff {𝒮 : Set (Set X)} {A : NonemptyCloseds X}
    {N : Set (NonemptyCloseds X)} : N ∈ @nhds _ (upperProximalTopology 𝒮) A ↔
      ∃ F : Finset (Set X), (∀ S ∈ F, S ∈ 𝒮) ∧
        (∀ S ∈ F, ∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))) ∧
        {C : NonemptyCloseds X | ∀ S ∈ F, ∃ ε > 0,
          Disjoint S (Metric.thickening ε (C : Set X))} ⊆ N := by
  rw [upperProximalTopology_def, @mem_nhds_induced _ _ (NonemptySubsets.upperProximalTopology 𝒮)]
  exact ⟨fun ⟨_, hM, hsub⟩ ↦ let ⟨F, hF, hA, hMsub⟩ :=
      NonemptySubsets.mem_nhds_upperProximalTopology_iff.mp hM
      ⟨F, hF, hA, fun C hC ↦ hsub (hMsub (by simpa using hC))⟩,
    fun ⟨F, hF, hA, hsub⟩ ↦ ⟨_, NonemptySubsets.mem_nhds_upperProximalTopology_iff.mpr
      ⟨F, hF, hA, Subset.rfl⟩, fun C hC ↦ hsub (by simpa using hC)⟩⟩

theorem tendsto_upperProximalTopology_iff {ι : Type*} {L : Filter ι} {𝒮 : Set (Set X)}
    {f : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperProximalTopology 𝒮) A) ↔
      ∀ S ∈ 𝒮, (∃ ε > 0, Disjoint S (Metric.thickening ε (A : Set X))) →
        ∀ᶠ i in L, ∃ δ > 0, Disjoint S (Metric.thickening δ (f i : Set X)) :=
  tendsto_induced_toNonemptySubsets.trans NonemptySubsets.tendsto_upperProximalTopology_iff

theorem upperProximalTopology_anti {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂) :
    upperProximalTopology 𝒮₂ ≤ upperProximalTopology 𝒮₁ :=
  induced_mono (NonemptySubsets.upperProximalTopology_anti h)

theorem upperDistTopology_le_upperProximalTopology (𝒮 : Set (Set X)) :
    upperDistTopology 𝒮 ≤ upperProximalTopology 𝒮 :=
  induced_mono (NonemptySubsets.upperDistTopology_le_upperProximalTopology 𝒮)

end InducedTopologies

section SpecializationsAndBridges
variable (X : Type*) [PseudoMetricSpace X]

/-- The **upper Wijsman topology** on `NonemptyCloseds X`, generated by nonempty finite sets. -/
@[instance_reducible] noncomputable def upperWijsman : TopologicalSpace (NonemptyCloseds X) :=
  upperDistTopology {S : Set X | S.Nonempty ∧ S.Finite}

theorem upperWijsman_def :
    upperWijsman X = upperDistTopology {S : Set X | S.Nonempty ∧ S.Finite} := by rfl

/-- The **upper Attouch–Wets topology** on `NonemptyCloseds X` (nonempty bounded sets). -/
@[instance_reducible] noncomputable def upperAttouchWets : TopologicalSpace (NonemptyCloseds X) :=
  upperDistTopology {S : Set X | S.Nonempty ∧ Bornology.IsBounded S}

theorem upperAttouchWets_def : upperAttouchWets X =
    upperDistTopology {S : Set X | S.Nonempty ∧ Bornology.IsBounded S} := by rfl

/-- The **upper Hausdorff distance topology** on `NonemptyCloseds X` (all nonempty sets). -/
@[instance_reducible] noncomputable def upperHausdorffDist :
    TopologicalSpace (NonemptyCloseds X) :=
  upperDistTopology {S : Set X | S.Nonempty}

theorem upperHausdorffDist_def :
    upperHausdorffDist X = upperDistTopology {S : Set X | S.Nonempty} := by rfl

variable {X}

/-- Equivalence on `NonemptyCloseds X` of `upperDistTopology` over finite sets and singletons. -/
theorem upperDistTopology_finite_eq_singleton :
    upperDistTopology {S : Set X | S.Nonempty ∧ S.Finite} =
      upperDistTopology {S : Set X | ∃ x : X, S = {x}} := by
  rw [upperDistTopology_def, upperDistTopology_def,
    NonemptySubsets.upperDistTopology_finite_eq_singleton]

/-- `upperWijsman X` agrees with the singleton-generated `upperDistTopology`. -/
theorem upperWijsman_eq_upperDistTopology_singleton :
    upperWijsman X = upperDistTopology {S : Set X | ∃ x : X, S = {x}} :=
  upperDistTopology_finite_eq_singleton

/-- Pointwise filter convergence characterization for `NonemptyCloseds.upperWijsman`. -/
theorem tendsto_upperWijsman_iff {ι : Type*} {L : Filter ι} {f : ι → NonemptyCloseds X}
    {A : NonemptyCloseds X} :
    Tendsto f L (@nhds _ (upperWijsman X) A) ↔ ∀ (x : X) (ε : ℝ), 0 < ε →
      ∀ᶠ i in L, Metric.infDist x (A : Set X) - Metric.infDist x (f i : Set X) < ε := by
  rw [upperWijsman_eq_upperDistTopology_singleton, tendsto_upperDistTopology_iff]
  exact ⟨fun h x ε hε ↦ (h {x} ⟨x, rfl⟩ ε hε).mono fun _ hi ↦ hi x rfl,
    fun h _ ⟨x, hx⟩ ε hε ↦ hx ▸ (h x ε hε).mono fun _ hi y hy ↦ by rwa [mem_singleton_iff.mp hy]⟩

theorem upperAttouchWets_le_upperWijsman : upperAttouchWets X ≤ upperWijsman X :=
  upperDistTopology_anti fun _ ⟨hne, hfin⟩ ↦ ⟨hne, hfin.isBounded⟩

theorem upperHausdorffDist_le_upperAttouchWets : upperHausdorffDist X ≤ upperAttouchWets X :=
  upperDistTopology_anti fun _ ⟨hne, _⟩ ↦ hne

/-- On `NonemptyCloseds X`, `upperHausdorffDist X` coincides with `upperHausdorff X`. -/
theorem upperHausdorffDist_eq_upperHausdorff : upperHausdorffDist X = upperHausdorff X := by
  refine TopologicalSpace.ext_nhds fun A ↦ Filter.ext fun N ↦ ?_
  have hne : ({S : Set X | S.Nonempty}).Nonempty := ⟨(A : Set X), A.nonempty⟩
  have hun : ∀ S₁ ∈ {S : Set X | S.Nonempty}, ∀ S₂ ∈ {S : Set X | S.Nonempty},
      S₁ ∪ S₂ ∈ {S : Set X | S.Nonempty} := fun _ h₁ _ _ ↦ h₁.mono subset_union_left
  rw [upperHausdorffDist_def, mem_nhds_upperDistTopology_iff_single hne hun,
    mem_nhds_upperHausdorff_iff]
  refine ⟨fun ⟨_, _, r, hr, hsub⟩ ↦ ⟨ENNReal.ofReal (r / 2), ENNReal.ofReal_pos.mpr (half_pos hr),
      fun B hB ↦ hsub fun x _ ↦ ?_⟩, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · suffices Metric.infDist x (A : Set X) - r / 2 ≤ Metric.infDist x (B : Set X) by linarith
    refine (Metric.le_infDist B.nonempty).mpr fun b hb ↦ ?_
    obtain ⟨a, ha, hba⟩ := Metric.infEDist_lt_iff.mp (Metric.infEDist_lt_of_excess_lt hb hB)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hr)] at hba
    linarith [(Metric.infDist_le_dist_of_mem ha).trans (dist_triangle x b a)]
  · obtain ⟨r, -, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr : 0 < r := ENNReal.ofReal_pos.mp hr_pos
    refine ⟨Set.univ, ⟨A.nonempty.some, trivial⟩, r / 2, half_pos hr, fun B hB ↦ hsub B ?_⟩
    refine (Metric.excess_le_iff.mpr fun b hb ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr) |>.trans hr_lt)
    obtain ⟨a, ha, hba⟩ := (Metric.infDist_lt_iff A.nonempty).mp (by
      have := hB b trivial; rwa [Metric.infDist_zero_of_mem hb, sub_zero] at this)
    exact (Metric.infEDist_le_edist_of_mem ha).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hba.le)

/-- On `NonemptyCloseds X`, `distTopology` on nonempty bounded sets equals `attouchWets X`. -/
theorem distTopology_bounded_eq_attouchWets :
    distTopology {S : Set X | S.Nonempty ∧ Bornology.IsBounded S} = attouchWets X := by
  refine TopologicalSpace.ext_nhds fun A ↦ Filter.ext fun N ↦ ?_
  obtain ⟨x₀, -⟩ := A.nonempty
  have hne : ({S : Set X | S.Nonempty ∧ Bornology.IsBounded S}).Nonempty :=
    ⟨{x₀}, singleton_nonempty x₀, Bornology.isBounded_singleton⟩
  have hun : ∀ S₁ ∈ {S : Set X | S.Nonempty ∧ Bornology.IsBounded S},
      ∀ S₂ ∈ {S : Set X | S.Nonempty ∧ Bornology.IsBounded S},
      S₁ ∪ S₂ ∈ {S : Set X | S.Nonempty ∧ Bornology.IsBounded S} :=
    fun _ h₁ _ h₂ ↦ ⟨h₁.1.mono subset_union_left, h₁.2.union h₂.2⟩
  rw [mem_nhds_distTopology_iff_single hne hun, mem_nhds_attouchWets_iff x₀]
  constructor
  · rintro ⟨S, ⟨_, hSb⟩, ε, hε, hsub⟩
    obtain ⟨R, hSR⟩ := (Metric.isBounded_iff_subset_ball x₀).mp hSb
    obtain ⟨n, hn⟩ := exists_nat_gt R; let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hSj : S ⊆ Metric.ball x₀ (j : ℝ) :=
      hSR.trans (Metric.ball_subset_ball (hn.trans (by exact_mod_cast Nat.lt_succ_self n)).le)
    refine ⟨min ε (1 / (j : ℝ)), lt_min hε (by positivity), fun B hB ↦ hsub fun x hx ↦ ?_⟩
    exact ((Metric.abs_infDist_sub_le_ballInfDistSup (hSj hx) _ _).trans_lt
      (Metric.ballInfDistSup_lt_of_attouchWetsDist_lt (min_le_right _ _) hB)).trans_le
      (min_le_left _ _)
  · rintro ⟨ε, hε, hsub⟩
    set ε' : ℝ := min ε 1; have hε'0 : 0 < ε' := lt_min hε zero_lt_one
    obtain ⟨j, hj1, hj2⟩ := Metric.exists_pnat_inv_lt_le hε'0 (min_le_right _ _)
    refine ⟨Metric.ball x₀ (j : ℝ), ⟨⟨x₀, Metric.mem_ball_self (Nat.cast_pos.mpr j.pos)⟩,
      Metric.isBounded_ball⟩, ε' / 2, half_pos hε'0, fun B hB ↦ hsub B ?_⟩
    exact ((Metric.attouchWetsDist_lt_iff hj1 hj2).mpr
      (((Metric.ballInfDistSup_le_iff (half_pos hε'0).le).mpr fun x hx ↦ (hB x hx).le).trans_lt
        (half_lt_self hε'0))).trans_le (min_le_left _ _)

/-- `NonemptyCloseds.attouchWets X` is finer than `NonemptyCloseds.upperAttouchWets X`. -/
theorem attouchWets_le_upperAttouchWets : attouchWets X ≤ upperAttouchWets X := by
  rw [← distTopology_bounded_eq_attouchWets, distTopology_eq_inf, ← upperAttouchWets_def]
  exact inf_le_left

end SpecializationsAndBridges
end NonemptyCloseds

/-! ### Part 5: Concrete Witnesses on `ℝ` -/

namespace NonemptySubsets
/-- Concrete non-vacuity witness: `NonemptySubsets ℝ` is nontrivial. -/
theorem nontrivial_real : Nontrivial (NonemptySubsets ℝ) := inferInstance
end NonemptySubsets

namespace NonemptyCloseds

private lemma infDist_pair_zero_succ_eq {R : ℝ} {n : ℕ} (hn : 2 * R < (n : ℝ) + 1)
    {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) R) :
    Metric.infDist x (pair (0 : ℝ) ((n : ℝ) + 1) : Set ℝ) =
      Metric.infDist x (singleton (0 : ℝ) : Set ℝ) := by
  have hxabs : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have h1 : |x - 0| < |x - ((n : ℝ) + 1)| := by
    have ⟨_, _⟩ := abs_lt.mp hxabs
    rw [sub_zero, abs_of_neg (by linarith : x - ((n : ℝ) + 1) < 0)]
    rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  refine le_antisymm (Metric.infDist_le_infDist_of_subset
    (by simp [coe_singleton, coe_pair]) (singleton 0).nonempty) ?_
  rw [coe_singleton, Metric.infDist_singleton, Metric.le_infDist (pair 0 _).nonempty]
  rintro y (rfl | rfl); exacts [le_rfl, by simpa [Real.dist_eq] using h1.le]

/-- Concrete convergence witness on `ℝ`: `{0, n + 1}` converges to `{0}` in `attouchWets ℝ`. -/
theorem tendsto_pair_zero_succ_attouchWets_real :
    Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (attouchWets ℝ) (singleton 0)) := by
  rw [← distTopology_bounded_eq_attouchWets, tendsto_distTopology_iff]
  rintro S ⟨_, hSb⟩ ε hε; obtain ⟨R, hSR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hSb
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max R 0); rw [eventually_atTop]
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  rw [infDist_pair_zero_succ_eq (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn))
    (Metric.ball_subset_ball (le_max_left R 0) (hSR hx)), sub_self, abs_zero]; exact hε

/-- Concrete separation witness on `ℝ`: `{0, n + 1}` fails to converge in
`upperHausdorffDist ℝ`. -/
theorem not_tendsto_pair_zero_succ_upperHausdorffDist_real :
    ¬ Tendsto (fun n : ℕ ↦ pair (0 : ℝ) ((n : ℝ) + 1)) atTop
      (@nhds _ (upperHausdorffDist ℝ) (singleton 0)) := by
  intro h; rw [upperHausdorffDist_def, tendsto_upperDistTopology_iff] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h Set.univ univ_nonempty 1 zero_lt_one)
  have hlt := hN N le_rfl ((N : ℝ) + 1) trivial
  have h0 : Metric.infDist ((N : ℝ) + 1) (singleton (0 : ℝ) : Set ℝ) = (N : ℝ) + 1 := by
    rw [coe_singleton, Metric.infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity)]
  rw [h0, Metric.infDist_zero_of_mem (by simp), sub_zero] at hlt
  linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]

/-- Strict separation on `ℝ`: `upperHausdorffDist ℝ ≠ upperAttouchWets ℝ`. -/
theorem upperHausdorffDist_ne_upperAttouchWets_real :
    upperHausdorffDist ℝ ≠ upperAttouchWets ℝ := fun heq ↦
  not_tendsto_pair_zero_succ_upperHausdorffDist_real (heq ▸
    tendsto_pair_zero_succ_attouchWets_real.mono_right
      (nhds_mono attouchWets_le_upperAttouchWets))

/-- Concrete non-$T_1$ witness on `ℝ`: `{0}` converges to `{0, 1}` in `upperHausdorffDist ℝ`. -/
theorem tendsto_const_singleton_upperHausdorffDist_real :
    Tendsto (fun _ : ℕ ↦ singleton (0 : ℝ)) atTop
      (@nhds _ (upperHausdorffDist ℝ) (pair 0 1)) := by
  rw [upperHausdorffDist_def, tendsto_upperDistTopology_iff]
  refine fun S _ ε hε ↦ Eventually.of_forall fun _ x _ ↦ ?_
  linarith [Metric.infDist_le_infDist_of_subset (x := x)
    (by simp [coe_singleton] : (singleton (0 : ℝ) : Set ℝ) ⊆ (pair (0 : ℝ) 1 : Set ℝ))
    (singleton 0).nonempty]

/-- Concrete separation witness on `ℝ`: `{0}` fails to converge to `{0, 1}` in `attouchWets ℝ`. -/
theorem not_tendsto_const_singleton_attouchWets_real :
    ¬ Tendsto (fun _ : ℕ ↦ singleton (0 : ℝ)) atTop (@nhds _ (attouchWets ℝ) (pair 0 1)) := by
  intro h; rw [← distTopology_bounded_eq_attouchWets, tendsto_distTopology_iff] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h {1} ⟨singleton_nonempty 1, Bornology.isBounded_singleton⟩ (1 / 2) (by norm_num))
  have hlt := hN N le_rfl 1 rfl
  have h1 : Metric.infDist (1 : ℝ) (singleton (0 : ℝ) : Set ℝ) = 1 := by
    rw [coe_singleton, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_one]
  rw [Metric.infDist_zero_of_mem (by simp : (1 : ℝ) ∈ (pair (0 : ℝ) 1 : Set ℝ)),
    h1, zero_sub, abs_neg, abs_one] at hlt; norm_num at hlt

/-- Strict separation on `ℝ`: `attouchWets ℝ ≠ upperAttouchWets ℝ`. -/
theorem attouchWets_ne_upperAttouchWets_real : attouchWets ℝ ≠ upperAttouchWets ℝ := fun heq ↦
  not_tendsto_const_singleton_attouchWets_real (heq ▸
    tendsto_const_singleton_upperHausdorffDist_real.mono_right
      (nhds_mono upperHausdorffDist_le_upperAttouchWets))

end NonemptyCloseds
end TopologicalSpace
