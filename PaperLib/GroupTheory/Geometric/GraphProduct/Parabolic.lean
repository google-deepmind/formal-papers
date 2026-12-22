module

public import PaperLib.GroupTheory.Geometric.GraphProduct.NormalForm
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.PushoutI

/-!
# Parabolic Subgroups, Amalgamated Splittings, and Specializations of Graph Products

For a simple graph `Γ : SimpleGraph V` and vertex groups `G : V → Type*`, this module develops the
functorial induced-subgraph embeddings `induceHom`, split retractions `retractHom`, and full
parabolic subgroups `parabolicSubgroup Γ G U` characterized by `supp(g) ⊆ U`, establishes the
closed-star direct product decomposition `closedStarEquivProd` and vertex-link `Monoid.PushoutI`
amalgamated splitting `amalgamEquiv`, and recovers the free product (`Γ = ⊥`) and finite direct
product (`Γ = ⊤` and finite cliques) specializations.

## Main declarations
- `SimpleGraph.GraphProduct.induceHom`, `SimpleGraph.GraphProduct.induceHomOfSubset`,
  `SimpleGraph.GraphProduct.retractHom`, `SimpleGraph.GraphProduct.parabolicSubgroup`,
  `SimpleGraph.GraphProduct.parabolicProj`,
  `SimpleGraph.GraphProduct.mem_parabolicSubgroup_iff_support_subset`,
  `SimpleGraph.GraphProduct.parabolicSubgroup_inf`
- `SimpleGraph.GraphProduct.closedStarEquivProd`, `SimpleGraph.GraphProduct.VertexLinkFactor`,
  `SimpleGraph.GraphProduct.vertexLinkDiagram`, `SimpleGraph.GraphProduct.amalgamEquiv`
- `SimpleGraph.GraphProduct.botEquivCoprodI`, `SimpleGraph.GraphProduct.shuffleEquiv_bot_iff`,
  `SimpleGraph.GraphProduct.isReducedWord_bot_iff`, `SimpleGraph.GraphProduct.topToPi`,
  `SimpleGraph.GraphProduct.topEquivPi`, `SimpleGraph.GraphProduct.induceEquivPiOfIsClique`
-/

public section

namespace SimpleGraph

namespace GraphProduct

section Parabolic

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Canonical homomorphism induced by the full subgraph on `U : Set V`. -/
def induceHom (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    GraphProduct (Γ.induce U) (fun u : U ↦ G u) →* GraphProduct Γ G :=
  lift (fun u : U ↦ of Γ G u.val) fun _ _ hadj g k ↦ commute_of_adj (Γ := Γ) (G := G) hadj g k

/-- Applying `induceHom Γ G U` to a vertex element `of _ u g` recovers `of Γ G u.1 g`. -/
@[simp, grind =] theorem induceHom_of (U : Set V) (u : U) (g : G u) :
    induceHom Γ G U (of (Γ.induce U) (fun w : U ↦ G w) u g) = of Γ G u.val g :=
  lift_of (Γ := Γ.induce U) (G := fun w : U ↦ G w) _ _ u g

/-- Canonical homomorphism between induced-subgraph products associated to `U₁ ⊆ U₂`. -/
def induceHomOfSubset (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] {U₁ U₂ : Set V}
    (h : U₁ ⊆ U₂) :
    GraphProduct (Γ.induce U₁) (fun u : U₁ ↦ G u) →*
      GraphProduct (Γ.induce U₂) (fun u : U₂ ↦ G u) :=
  lift (fun u : U₁ ↦ of (Γ.induce U₂) (fun w : U₂ ↦ G w) ⟨u.val, h u.property⟩) fun u v hadj g k ↦
    commute_of_adj (Γ := Γ.induce U₂) (G := fun w : U₂ ↦ G w)
      (u := ⟨u.val, h u.property⟩) (v := ⟨v.val, h v.property⟩) hadj g k

/-- Applying `induceHomOfSubset Γ G h` to a vertex element shifts its vertex into `U₂`. -/
@[simp, grind =] theorem induceHomOfSubset_of {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) (u : U₁) (g : G u) :
    induceHomOfSubset Γ G h (of (Γ.induce U₁) (fun w : U₁ ↦ G w) u g) =
      of (Γ.induce U₂) (fun w : U₂ ↦ G w) ⟨u.val, h u.property⟩ g :=
  lift_of (Γ := Γ.induce U₁) (G := fun w : U₁ ↦ G w) _ _ u g

/-- Composition of `induceHom Γ G U₂` with `induceHomOfSubset Γ G h` equals `induceHom Γ G U₁`.
-/
@[simp] theorem induceHom_comp_induceHomOfSubset {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    (induceHom Γ G U₂).comp (induceHomOfSubset Γ G h) = induceHom Γ G U₁ := by
  ext u g; simp

/-- Pointwise compatibility of `induceHom` and `induceHomOfSubset` for `U₁ ⊆ U₂`. -/
@[simp, grind =] theorem induceHom_induceHomOfSubset {U₁ U₂ : Set V} (h : U₁ ⊆ U₂)
    (x : GraphProduct (Γ.induce U₁) (fun u : U₁ ↦ G u)) :
    induceHom Γ G U₂ (induceHomOfSubset Γ G h x) = induceHom Γ G U₁ x :=
  DFunLike.congr_fun (induceHom_comp_induceHomOfSubset h) x

/-- Canonical split retraction `r_U` onto the induced-subgraph product over `U : Set V`. -/
noncomputable def retractHom (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    GraphProduct Γ G →* GraphProduct (Γ.induce U) (fun u : U ↦ G u) := by
  classical
  exact lift (fun v ↦ if hv : v ∈ U then of (Γ.induce U) (fun u : U ↦ G u) ⟨v, hv⟩ else 1) fun u v
    hadj g k ↦ by
      if hu : u ∈ U then
        if hv : v ∈ U then
          simp only [hu, hv, ↓reduceDIte]
          exact commute_of_adj (Γ := Γ.induce U) (G := fun w : U ↦ G w) (u := ⟨u, hu⟩) (v := ⟨v,
            hv⟩) hadj g k
        else simp [hu, hv]
      else simp [hu]

/-- On vertices `u ∈ U`, `retractHom Γ G U` acts as the identity into the induced product. -/
@[simp, grind =] theorem retractHom_of_mem {U : Set V} {u : V} (hu : u ∈ U) (g : G u) :
    retractHom Γ G U (of Γ G u g) = of (Γ.induce U) (fun w : U ↦ G w) ⟨u, hu⟩ g := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hu]

/-- On vertices `w ∉ U`, `retractHom Γ G U` kills the vertex group `G w`. -/
@[simp, grind =] theorem retractHom_of_notMem {U : Set V} {w : V} (hw : w ∉ U) (g : G w) :
    retractHom Γ G U (of Γ G w g) = 1 := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hw]

/-- `retractHom Γ G U` is a left inverse to `induceHom Γ G U` as a homomorphism. -/
@[simp] theorem retractHom_comp_induceHom (U : Set V) :
    (retractHom Γ G U).comp (induceHom Γ G U) = MonoidHom.id _ := by
  ext u g; simp [u.property]

/-- `retractHom Γ G U` is a left inverse to `induceHom Γ G U`. -/
@[simp, grind =] theorem retractHom_induceHom (U : Set V)
    (x : GraphProduct (Γ.induce U) (fun u : U ↦ G u)) :
    retractHom Γ G U (induceHom Γ G U x) = x :=
  DFunLike.congr_fun (retractHom_comp_induceHom U) x

/-- The canonical homomorphism `induceHom Γ G U` is injective. -/
theorem induceHom_injective (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    Function.Injective (induceHom Γ G U) :=
  Function.LeftInverse.injective (retractHom_induceHom U)

/-- The canonical homomorphism `induceHomOfSubset Γ G h` for `U₁ ⊆ U₂` is injective. -/
theorem induceHomOfSubset_injective {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    Function.Injective (induceHomOfSubset Γ G h) :=
  .of_comp (f := induceHom Γ G U₂) fun _ _ hxy ↦ induceHom_injective Γ G U₁ (by simpa using hxy)

/-- The split retraction `retractHom Γ G U` is surjective. -/
theorem retractHom_surjective (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    Function.Surjective (retractHom Γ G U) := fun x ↦
  ⟨induceHom Γ G U x, retractHom_induceHom U x⟩

/-- Full parabolic subgroup `G_U ≤ GraphProduct Γ G`, defined as `(induceHom Γ G U).range`. -/
def parabolicSubgroup (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    Subgroup (GraphProduct Γ G) :=
  (induceHom Γ G U).range

/-- Definitional membership characterization for `parabolicSubgroup Γ G U`. -/
theorem mem_parabolicSubgroup_def {U : Set V} {g : GraphProduct Γ G} :
    g ∈ parabolicSubgroup Γ G U ↔
      ∃ x : GraphProduct (Γ.induce U) (fun u : U ↦ G u), induceHom Γ G U x = g :=
  Iff.rfl

/-- Canonical idempotent endomorphism `π_U = ι_U ∘ r_U` projecting onto `G_U`. -/
noncomputable def parabolicProj (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    GraphProduct Γ G →* GraphProduct Γ G :=
  (induceHom Γ G U).comp (retractHom Γ G U)

/-- Definitional factorization `parabolicProj Γ G U = (induceHom Γ G U).comp (retractHom Γ G U)`.
-/
theorem parabolicProj_def (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (U : Set V) :
    parabolicProj Γ G U = (induceHom Γ G U).comp (retractHom Γ G U) := (rfl)

/-- `parabolicProj Γ G U` fixes vertex elements `of Γ G u g` for `u ∈ U`. -/
@[simp, grind =] theorem parabolicProj_of_mem {U : Set V} {u : V} (hu : u ∈ U) (g : G u) :
    parabolicProj Γ G U (of Γ G u g) = of Γ G u g := by
  simp [parabolicProj_def, hu]

/-- `parabolicProj Γ G U` kills vertex elements `of Γ G w g` for `w ∉ U`. -/
@[simp, grind =] theorem parabolicProj_of_notMem {U : Set V} {w : V} (hw : w ∉ U) (g : G w) :
    parabolicProj Γ G U (of Γ G w g) = 1 := by
  simp [parabolicProj_def, hw]

/-- Composition of parabolic projections corresponds to intersection of vertex subsets. -/
@[simp, grind =] theorem parabolicProj_comp_parabolicProj (U U' : Set V) :
    (parabolicProj Γ G U).comp (parabolicProj Γ G U') = parabolicProj Γ G (U ∩ U') := by
  ext v g; classical
  if hv' : v ∈ U' then
    if hv : v ∈ U then simp [hv, hv', show v ∈ U ∩ U' from ⟨hv, hv'⟩]
    else simp [hv, hv', show v ∉ U ∩ U' from fun h ↦ hv h.1]
  else simp [hv', show v ∉ U ∩ U' from fun h ↦ hv' h.2]

/-- Pointwise composition law for `parabolicProj`: `π_U (π_{U'} g) = π_{U ∩ U'} g`. -/
@[simp, grind =] theorem parabolicProj_parabolicProj (U U' : Set V) (g : GraphProduct Γ G) :
    parabolicProj Γ G U (parabolicProj Γ G U' g) = parabolicProj Γ G (U ∩ U') g :=
  DFunLike.congr_fun (parabolicProj_comp_parabolicProj U U') g

/-- An element belongs to `parabolicSubgroup Γ G U` iff it is fixed by `parabolicProj Γ G U`. -/
theorem mem_parabolicSubgroup_iff_parabolicProj_eq {U : Set V} {g : GraphProduct Γ G} :
    g ∈ parabolicSubgroup Γ G U ↔ parabolicProj Γ G U g = g :=
  ⟨by rintro ⟨x, rfl⟩; simp [parabolicProj_def], fun hg ↦ ⟨retractHom Γ G U g, hg⟩⟩

private def liftInducedWord {U : Set V} (W₀ : List (Syllable (fun u : U ↦ G u))) :
    List (Syllable G) :=
  W₀.map fun s ↦ ⟨s.1.val, s.2⟩

private lemma evalWord_liftInducedWord {U : Set V} (W₀ : List (Syllable (fun u : U ↦ G u))) :
    induceHom Γ G U (evalWord (Γ.induce U) W₀) = evalWord Γ (liftInducedWord W₀) := by
  induction W₀ <;> simp [liftInducedWord, *]

private lemma isReducedWord_liftInducedWord {U : Set V} {W₀ : List (Syllable (fun u : U ↦ G u))}
    (hW₀ : IsReducedWord (Γ.induce U) W₀) : IsReducedWord Γ (liftInducedWord W₀) := by
  rw [isReducedWord_def] at hW₀ ⊢
  intro i j hij hv
  have hlen : (liftInducedWord W₀).length = W₀.length := List.length_map _
  have hget : ∀ idx : Fin (liftInducedWord W₀).length, ((liftInducedWord W₀)[idx]).1 =
      (W₀[idx.val]'(hlen ▸ idx.isLt)).1.val := fun idx ↦ by
    change ((W₀.map fun s ↦ (⟨s.1.val, s.2⟩ : Syllable G))[idx.val]).1 = _; simp
  let i₀ : Fin W₀.length := ⟨i.val, hlen ▸ i.isLt⟩; let j₀ : Fin W₀.length := ⟨j.val, hlen ▸ j.isLt⟩
  have hv₀ : (W₀[i₀]).1 = (W₀[j₀]).1 := Subtype.ext <| by
    change (W₀[i.val]'(hlen ▸ i.isLt)).1.val =
        (W₀[j.val]'(hlen ▸ j.isLt)).1.val; rwa [← hget i, ← hget j]
  obtain ⟨k₀, hik₀, hkj₀, hnotadj⟩ := hW₀ i₀ j₀ hij hv₀
  refine ⟨⟨k₀.val, hlen.symm ▸ k₀.isLt⟩, hik₀, hkj₀, ?_⟩
  rw [hget i, hget ⟨k₀.val, hlen.symm ▸ k₀.isLt⟩]; exact hnotadj

/-- Characterization of full parabolic subgroups by vertex support: `G_U = {g | supp(g) ⊆ U}`. -/
@[simp, grind =] theorem mem_parabolicSubgroup_iff_support_subset {U : Set V}
    {g : GraphProduct Γ G} : g ∈ parabolicSubgroup Γ G U ↔ (support g : Set V) ⊆ U := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨W₀, hW₀, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ.induce U) x
    rw [evalWord_liftInducedWord, support_evalWord_of_isReducedWord (isReducedWord_liftInducedWord
      hW₀)]
    intro v hv; rw [Finset.mem_coe, mem_wordSupport_iff] at hv
    rcases hv with ⟨_, hs, rfl⟩; obtain ⟨s₀, _, rfl⟩ := List.mem_map.mp hs; exact s₀.1.property
  · obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
    rw [support_evalWord_of_isReducedWord hW] at hsub
    have hall : ∀ s ∈ W, s.1 ∈ U := fun s hs ↦ hsub (Finset.mem_coe.mpr (mem_wordSupport_iff.mpr ⟨s,
      hs, rfl⟩))
    clear hW hsub
    induction W with
    | nil => rw [evalWord_nil]; exact (parabolicSubgroup Γ G U).one_mem
    | cons s W ih =>
      rw [evalWord_cons]
      exact (parabolicSubgroup Γ G U).mul_mem ⟨of (Γ.induce U) _ ⟨s.1, hall s List.mem_cons_self⟩
        s.2.val, induceHom_of U ⟨s.1, hall s List.mem_cons_self⟩ s.2.val⟩ (ih fun t ht ↦ hall t
        (List.mem_cons_of_mem s ht))

/-- Intersection formula for full parabolic subgroups: `G_U ⊓ G_{U'} = G_{U ∩ U'}`. -/
@[simp, grind =] theorem parabolicSubgroup_inf (U U' : Set V) :
    parabolicSubgroup Γ G U ⊓ parabolicSubgroup Γ G U' = parabolicSubgroup Γ G (U ∩ U') := by
  ext g; simp [Subgroup.mem_inf, Set.subset_inter_iff]

end Parabolic

section AmalgamSplitting

variable {V : Type*} (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)]

private lemma mem_neighborSet_of_mem_insert_of_ne {w u : V} (hu : u ∈ insert w (Γ.neighborSet w))
    (hne : u ≠ w) : u ∈ Γ.neighborSet w :=
  (Set.mem_insert_iff.mp hu).resolve_left hne

private lemma commute_of_closedStar_link (w : V) (g : G w)
    (c : GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u)) :
    Commute (of (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) ⟨w, Set.mem_insert w _⟩ g)
      (induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w)) c) := by
  induction c using induction_on with
  | one => simp
  | of u k =>
    rw [induceHomOfSubset_of]
    exact commute_of_adj (Γ := Γ.induce (insert w (Γ.neighborSet w)))
      (G := fun v : ↑(insert w (Γ.neighborSet w)) ↦ G v)
      (u := ⟨w, Set.mem_insert w _⟩) (v :=
          ⟨u.val, Set.mem_insert_of_mem w u.property⟩) u.property g k
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul_right hy

private def castGroupHom {u w : V} (G : V → Type*) [∀ v, Group (G v)] (h : u = w) : G u →* G w :=
  ⟨⟨fun x ↦ h ▸ x, by cases h; rfl⟩, fun _ _ ↦ by cases h; rfl⟩

/-- **Closed-Star Product Decomposition**: for any vertex `w`, the induced-subgraph product on
`insert w (Γ.neighborSet w)` decomposes as `G w × GraphProduct (Γ.induce (Γ.neighborSet w)) _`. -/
noncomputable def closedStarEquivProd (w : V) :
    GraphProduct (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) ≃*
      G w × GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u) :=
  let toProd : GraphProduct (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) →* G w ×
      GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u) := by classical
    exact lift (fun v ↦ if hv : v.val = w then (MonoidHom.inl (G w) _).comp (castGroupHom G hv)
        else (MonoidHom.inr (G w) _).comp (of (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u)
          ⟨v.val, mem_neighborSet_of_mem_insert_of_ne Γ v.property hv⟩)) fun u v hadj g k ↦ by
      have hne : u.val ≠ v.val := Subtype.coe_ne_coe.mpr hadj.ne
      if hu : u.val = w then
        simp only [hu, show v.val ≠ w from fun h ↦ hne (hu.trans h.symm), ↓reduceDIte,
          MonoidHom.comp_apply]
        exact Prod.commute_iff.mpr ⟨by simp, by simp⟩
      else if hv : v.val = w then
        simp only [hu, hv, ↓reduceDIte, MonoidHom.comp_apply]
        exact Prod.commute_iff.mpr ⟨by simp, by simp⟩
      else
        simp only [hu, hv, ↓reduceDIte, MonoidHom.comp_apply, MonoidHom.inr_apply]
        exact Prod.commute_iff.mpr ⟨Commute.one_left 1, commute_of_adj (Γ := Γ.induce
          (Γ.neighborSet w)) (G := fun z ↦ G z) (u := ⟨u.val, mem_neighborSet_of_mem_insert_of_ne Γ
          u.property hu⟩) (v :=
              ⟨v.val, mem_neighborSet_of_mem_insert_of_ne Γ v.property hv⟩) hadj g k⟩
  let fromProd : G w × GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u) →*
      GraphProduct (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) :=
    ⟨⟨fun p ↦ of (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) ⟨w, Set.mem_insert w _⟩ p.1 *
      induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w)) p.2, by simp⟩, fun p₁ p₂ ↦ by
      dsimp only; rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, mul_assoc]; congr 1
      rw [← mul_assoc, (commute_of_closedStar_link Γ G w p₂.1 p₁.2).eq, mul_assoc]⟩
  MonoidHom.toMulEquiv toProd fromProd (hom_ext' fun ⟨v, hv⟩ g ↦ by classical
      dsimp only [toProd, fromProd, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.id_apply]
      rw [lift_of]; if hvw : v = w then subst hvw; simp [castGroupHom] else simp [hvw])
    (MonoidHom.ext fun ⟨g, c⟩ ↦ by classical
      have hcomp : toProd.comp (induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w))) =
          MonoidHom.inr (G w) _ :=
        hom_ext' fun ⟨u, hu⟩ _ ↦ by simp [toProd, ((Γ.mem_neighborSet w u).mp hu).ne']
      have hc : toProd (induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w)) c) = (1, c) :=
        DFunLike.congr_fun hcomp c
      dsimp only [fromProd, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.id_apply]
      rw [map_mul, hc, show toProd (of _ _ ⟨w, Set.mem_insert w _⟩ g) = (g, 1) by
        simp [toProd, castGroupHom]]; simp)

/-- Evaluating `(closedStarEquivProd Γ G w).symm` multiplies the star-center generator by the
induced link element. -/
@[simp] theorem closedStarEquivProd_symm_apply (w : V) (g : G w)
    (c : GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u)) :
    (closedStarEquivProd Γ G w).symm (g, c) =
      of (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v) ⟨w, Set.mem_insert w _⟩ g *
        induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w)) c := by
  simp [closedStarEquivProd]

/-- Factor groups `G(Γ[V \ {w}])` (`false`) and `G(Γ[st_Γ(w)])` (`true`) at `w`. -/
abbrev VertexLinkFactor (w : V) : Bool → Type _
  | false => GraphProduct (Γ.induce {w}ᶜ) (fun u ↦ G u)
  | true => GraphProduct (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v)

/-- Group structure on each leg `VertexLinkFactor Γ G w b`. -/
instance instGroupVertexLinkFactor (w : V) : ∀ b, Group (VertexLinkFactor Γ G w b)
  | false | true => inferInstance

/-- Amalgamation diagram `C → A` (`false`) and `C → B` (`true`) over `C = G(Γ[lk_Γ(w)])`. -/
def vertexLinkDiagram (w : V) :
    ∀ b : Bool,
      GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u) →* VertexLinkFactor Γ G w b
  | false => induceHomOfSubset Γ G fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
  | true => induceHomOfSubset Γ G (Set.subset_insert w (Γ.neighborSet w))

/-- Both leg homomorphisms of `vertexLinkDiagram` are injective. -/
theorem vertexLinkDiagram_injective (w : V) : ∀ b, Function.Injective (vertexLinkDiagram Γ G w b)
  | false => induceHomOfSubset_injective fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
  | true => induceHomOfSubset_injective (Set.subset_insert w (Γ.neighborSet w))

/-- **Vertex-Link Amalgamated Product Splitting**: `Monoid.PushoutI (vertexLinkDiagram Γ G w)` is
canonically isomorphic to `GraphProduct Γ G`. -/
noncomputable def amalgamEquiv (w : V) :
    Monoid.PushoutI (vertexLinkDiagram Γ G w) ≃* GraphProduct Γ G :=
  let fFactor : ∀ b : Bool, VertexLinkFactor Γ G w b →* GraphProduct Γ G
    | false => induceHom Γ G {w}ᶜ
    | true => induceHom Γ G (insert w (Γ.neighborSet w))
  let toGP : Monoid.PushoutI (vertexLinkDiagram Γ G w) →* GraphProduct Γ G := Monoid.PushoutI.lift
    fFactor (induceHom Γ G (Γ.neighborSet w)) fun
      | false => induceHom_comp_induceHomOfSubset fun u hu ↦ ((Γ.mem_neighborSet w u).mp hu).ne'
      | true => induceHom_comp_induceHomOfSubset (Set.subset_insert w (Γ.neighborSet w))
  have hinv : ∃ fromGP : GraphProduct Γ G →* Monoid.PushoutI (vertexLinkDiagram Γ G w),
      fromGP.comp toGP = MonoidHom.id _ ∧ toGP.comp fromGP = MonoidHom.id _ := by classical
    let φ : ∀ v : V, G v →* Monoid.PushoutI (vertexLinkDiagram Γ G w) := fun v ↦
      if hv : v = w then (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ G w) true).comp
          (of (Γ.induce (insert w (Γ.neighborSet w))) (fun u ↦ G u)
            ⟨v, Set.mem_insert_iff.mpr (.inl hv)⟩)
      else (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ G w) false).comp
          (of (Γ.induce {w}ᶜ) (fun u ↦ G u) ⟨v, hv⟩)
    have hφ_link (u : V) (hadj : Γ.Adj w u) (k : G u) : φ u k = Monoid.PushoutI.of (φ :=
        vertexLinkDiagram Γ G w) true (of (Γ.induce (insert w (Γ.neighborSet w))) (fun z ↦ G z)
        ⟨u, Set.mem_insert_of_mem w hadj⟩ k) := by
      have hne : u ≠ w := hadj.ne'; simp only [φ, hne, ↓reduceDIte, MonoidHom.comp_apply]
      have h₁ : (of (Γ.induce {w}ᶜ) (fun z ↦ G z) ⟨u, hne⟩ k : VertexLinkFactor Γ G w false) =
          vertexLinkDiagram Γ G w false (of (Γ.induce (Γ.neighborSet w)) (fun z ↦ G z) ⟨u, hadj⟩ k)
          := (induceHomOfSubset_of (Γ := Γ) (G := G)
            (fun z hz ↦ ((Γ.mem_neighborSet w z).mp hz).ne') ⟨u, hadj⟩ k).symm
      have h₂ : (of (Γ.induce (insert w (Γ.neighborSet w))) (fun z ↦ G z)
          ⟨u, Set.mem_insert_of_mem w hadj⟩ k : VertexLinkFactor Γ G w true) =
          vertexLinkDiagram Γ G w true (of (Γ.induce (Γ.neighborSet w)) (fun z ↦ G z) ⟨u, hadj⟩ k)
          := (induceHomOfSubset_of (Γ := Γ) (G := G) (Set.subset_insert w _) ⟨u, hadj⟩ k).symm
      rw [h₁, h₂, Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]
    let fromGP : GraphProduct Γ G →* Monoid.PushoutI (vertexLinkDiagram Γ G w) := lift φ fun x y
      hadj g k ↦ by
        if hx : x = w then
          subst hx; rw [hφ_link y hadj k]; simp only [φ, ↓reduceDIte, MonoidHom.comp_apply]
          exact (commute_of_adj (Γ := Γ.induce (insert x (Γ.neighborSet x))) (G := fun z ↦ G z)
            (u := ⟨x, Set.mem_insert_iff.mpr (.inl rfl)⟩) (v := ⟨y, Set.mem_insert_of_mem x hadj⟩)
            hadj g k).map (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ G x) true)
        else if hy : y = w then
          subst hy; rw [hφ_link x hadj.symm g]; simp only [φ, ↓reduceDIte, MonoidHom.comp_apply]
          exact (commute_of_adj (Γ := Γ.induce (insert y (Γ.neighborSet y))) (G := fun z ↦ G z)
            (u := ⟨x, Set.mem_insert_of_mem y hadj.symm⟩) (v := ⟨y, Set.mem_insert_iff.mpr (.inl
            rfl)⟩) hadj g k).map (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ G y) true)
        else
          simp only [φ, hx, hy, ↓reduceDIte, MonoidHom.comp_apply]
          exact (commute_of_adj (Γ := Γ.induce {w}ᶜ) (G := fun z ↦ G z) (u := ⟨x, hx⟩)
            (v := ⟨y, hy⟩) hadj g k).map (Monoid.PushoutI.of (φ := vertexLinkDiagram Γ G w) false)
    exact ⟨fromGP, Monoid.PushoutI.hom_ext_nonempty fun
      | false => hom_ext' fun ⟨u, hu⟩ g ↦ by
          have hne : u ≠ w := hu; simp [toGP, fromGP, fFactor, φ, hne]
      | true => hom_ext' fun ⟨v, hv⟩ g ↦ by
          if hvw : v = w then subst hvw; simp [toGP, fromGP, fFactor, φ]
          else
            simp only [toGP, fromGP, fFactor, MonoidHom.comp_apply, MonoidHom.id_apply,
              Monoid.PushoutI.lift_of, induceHom_of, lift_of]
            exact hφ_link v (mem_neighborSet_of_mem_insert_of_ne Γ hv hvw) g,
      hom_ext' fun v g ↦ by
        if hvw : v = w then subst hvw; simp [toGP, fromGP, fFactor, φ]
        else simp [toGP, fromGP, fFactor, φ, hvw]⟩
  MonoidHom.toMulEquiv toGP hinv.choose hinv.choose_spec.1 hinv.choose_spec.2

/-- Action of `amalgamEquiv` on the complement-of-`w` factor (`false`). -/
@[grind =] theorem amalgamEquiv_of_false (w : V)
    (x : GraphProduct (Γ.induce {w}ᶜ) (fun u ↦ G u)) :
    amalgamEquiv Γ G w (Monoid.PushoutI.of false x) = induceHom Γ G {w}ᶜ x := by
  simp [amalgamEquiv]

/-- Action of `amalgamEquiv` on the closed-star-of-`w` factor (`true`). -/
@[grind =] theorem amalgamEquiv_of_true (w : V)
    (x : GraphProduct (Γ.induce (insert w (Γ.neighborSet w))) (fun v ↦ G v)) :
    amalgamEquiv Γ G w (Monoid.PushoutI.of true x) =
      induceHom Γ G (insert w (Γ.neighborSet w)) x := by
  simp [amalgamEquiv]

/-- Action of `amalgamEquiv` on the amalgamating link subgroup (`base`). -/
@[simp, grind =] theorem amalgamEquiv_base (w : V)
    (x : GraphProduct (Γ.induce (Γ.neighborSet w)) (fun u ↦ G u)) :
    amalgamEquiv Γ G w (Monoid.PushoutI.base (vertexLinkDiagram Γ G w) x) =
      induceHom Γ G (Γ.neighborSet w) x := by
  simp [amalgamEquiv]

end AmalgamSplitting

section Specializations

variable {V : Type*}

/-- **Free-Product Specialization (`Γ = ⊥`)**: `Monoid.CoprodI G ≃* GraphProduct ⊥ G`. -/
def botEquivCoprodI (G : V → Type*) [∀ v, Group (G v)] :
    Monoid.CoprodI G ≃* GraphProduct (⊥ : SimpleGraph V) G :=
  MonoidHom.toMulEquiv (mk ⊥ G)
    (lift (fun v ↦ Monoid.CoprodI.of (i := v)) fun _ _ h ↦ ((SimpleGraph.bot_adj _ _).mp h).elim)
    (by ext v g; simp) (by ext v g; simp)

/-- `botEquivCoprodI G` maps free-product inclusions `Monoid.CoprodI.of g` to `of ⊥ G v g`. -/
@[simp, grind =] theorem botEquivCoprodI_of (G : V → Type*) [∀ v, Group (G v)] (v : V) (g : G v) :
    botEquivCoprodI G (Monoid.CoprodI.of g) = of ⊥ G v g :=
  mk_coprodI_of v g

/-- `(botEquivCoprodI G).symm` maps `of ⊥ G v g` back to `Monoid.CoprodI.of g`. -/
@[simp, grind =] theorem botEquivCoprodI_symm_of (G : V → Type*) [∀ v, Group (G v)] (v : V)
    (g : G v) : (botEquivCoprodI G).symm (of ⊥ G v g) = Monoid.CoprodI.of g := by
  simp [botEquivCoprodI]

/-- Over `⊥`, every shuffle-equivalence class is a singleton. -/
@[simp, grind =] theorem shuffleEquiv_bot_iff {G : V → Type*} [∀ v, One (G v)]
    {W₁ W₂ : List (Syllable G)} : ShuffleEquiv (⊥ : SimpleGraph V) W₁ W₂ ↔ W₁ = W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl _⟩
  rw [shuffleEquiv_def] at h
  exact h.rec (fun _ _ ⟨_, _, _, _, hadj⟩ ↦ ((SimpleGraph.bot_adj _ _).mp hadj).elim)
    (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Over `⊥`, a syllable word is reduced iff no two adjacent syllables share a vertex. -/
@[simp, grind =] theorem isReducedWord_bot_iff {G : V → Type*} [∀ v, One (G v)]
    {W : List (Syllable G)} :
    IsReducedWord (⊥ : SimpleGraph V) W ↔ W.IsChain fun s t ↦ s.1 ≠ t.1 := by
  rw [isReducedWord_iff_forall_shuffleEquiv_isChain]; simp

/-- Canonical homomorphism from `GraphProduct ⊤ G` to the direct product `∀ v, G v`. -/
noncomputable def topToPi (G : V → Type*) [∀ v, Group (G v)] :
    GraphProduct (⊤ : SimpleGraph V) G →* ∀ v, G v := by
  classical
  exact lift (fun v ↦ MonoidHom.mulSingle G v) fun u v hadj g k ↦ by
    have huv : u ≠ v := hadj.ne; rw [commute_iff_eq]; ext w
    if hu : w = u then subst hu; simp [huv] else simp [hu]

/-- On the matching coordinate `v`, `topToPi G (of ⊤ G v g)` evaluates to `g`. -/
@[simp, grind =] theorem topToPi_of_same (G : V → Type*) [∀ v, Group (G v)] (v : V) (g : G v) :
    topToPi G (of ⊤ G v g) v = g := by
  classical dsimp only [topToPi]; rw [lift_of (Γ := ⊤)]; simp

/-- On any coordinate `v ≠ u`, `topToPi G (of ⊤ G u g)` evaluates to `1`. -/
@[simp, grind =] theorem topToPi_of_ne (G : V → Type*) [∀ v, Group (G v)] {u v : V} (h : v ≠ u)
    (g : G u) : topToPi G (of ⊤ G u g) v = 1 := by
  classical dsimp only [topToPi]; rw [lift_of (Γ := ⊤)]; simp [h]

/-- **Direct-Product Specialization (`Γ = ⊤`, `Finite V`)**: `GraphProduct ⊤ G ≃* ∀ v, G v`. -/
noncomputable def topEquivPi (G : V → Type*) [∀ v, Group (G v)] [Finite V] :
    GraphProduct (⊤ : SimpleGraph V) G ≃* ∀ v, G v :=
  have hinv : ∃ fromPi : (∀ v, G v) →* GraphProduct (⊤ : SimpleGraph V) G,
      fromPi.comp (topToPi G) = MonoidHom.id _ ∧ (topToPi G).comp fromPi = MonoidHom.id _ := by
    let _ : Fintype V := Fintype.ofFinite V; classical
    have hcomm (x : ∀ v, G v) : ((Finset.univ : Finset V) : Set V).Pairwise (Function.onFun Commute
        fun v ↦ of ⊤ G v (x v)) := fun u _ v _ huv ↦ commute_of_adj (Γ := ⊤) (G := G)
        ((SimpleGraph.top_adj u v).mpr huv) (x u) (x v)
    let fromPi : (∀ v, G v) →* GraphProduct (⊤ : SimpleGraph V) G :=
      ⟨⟨fun x ↦ Finset.univ.noncommProd (fun v ↦ of ⊤ G v (x v)) (hcomm x),
        Finset.noncommProd_induction _ _ _ (· = 1) (by rintro _ _ rfl rfl; simp) rfl
          fun _ _ ↦ by simp⟩, fun x y ↦
        (Finset.noncommProd_congr rfl (fun _ _ ↦ by simp) (hcomm (x * y))).trans
          (Finset.noncommProd_mul_distrib _ _ (hcomm x) (hcomm y) fun u _ v _ huv ↦
            commute_of_adj (Γ := ⊤) (G := G) ((SimpleGraph.top_adj u v).mpr huv) (y u) (x v))⟩
    refine ⟨fromPi, hom_ext' fun v g ↦ ?_, MonoidHom.ext fun x ↦ ?_⟩
    · dsimp only [fromPi, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply]
      rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v), topToPi_of_same]
      have herase : (Finset.univ.erase v).noncommProd (fun w ↦ of ⊤ G w (topToPi G (of ⊤ G v g) w))
          (fun x _ y _ hxy ↦ hcomm _ (Finset.mem_univ x) (Finset.mem_univ y) hxy) = 1 :=
        Finset.noncommProd_induction _ _ _ (· = 1) (by rintro _ _ rfl rfl; simp) rfl fun w hw ↦ by
          rw [topToPi_of_ne G (Finset.ne_of_mem_erase hw), map_one]
      rw [herase, mul_one]
    · ext w; dsimp only [fromPi, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.id_apply]
      let evalAt := (Pi.evalMonoidHom G w).comp (topToPi G)
      change evalAt (Finset.univ.noncommProd (fun v ↦ of ⊤ G v (x v)) (hcomm x)) = x w
      rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ w), map_mul,
        show evalAt (of ⊤ G w (x w)) = x w from topToPi_of_same G w (x w)]
      have herase : evalAt ((Finset.univ.erase w).noncommProd (fun v ↦ of ⊤ G v (x v)) (fun u _ v _
          huv ↦ hcomm x (Finset.mem_univ u) (Finset.mem_univ v) huv)) = 1 :=
        Finset.noncommProd_induction _ _ _ (fun z ↦ evalAt z = 1)
          (fun _ _ ha hb ↦ by rw [map_mul, ha, hb, mul_one]) (map_one evalAt)
          fun v hv ↦ topToPi_of_ne G (Finset.ne_of_mem_erase hv).symm (x v)
      rw [herase, mul_one]
  MonoidHom.toMulEquiv (topToPi G) hinv.choose hinv.choose_spec.1 hinv.choose_spec.2

/-- On the matching coordinate `v`, `topEquivPi G (of ⊤ G v g)` evaluates to `g`. -/
@[simp, grind =] theorem topEquivPi_of_same (G : V → Type*) [∀ v, Group (G v)] [Finite V] (v : V)
    (g : G v) : topEquivPi G (of ⊤ G v g) v = g :=
  topToPi_of_same G v g

/-- On any coordinate `v ≠ u`, `topEquivPi G (of ⊤ G u g)` evaluates to `1`. -/
@[simp, grind =] theorem topEquivPi_of_ne (G : V → Type*) [∀ v, Group (G v)] [Finite V] {u v : V}
    (h : v ≠ u) (g : G u) : topEquivPi G (of ⊤ G u g) v = 1 :=
  topToPi_of_ne G h g

/-- Over any finite clique `U : Set V` of `Γ`, the induced-subgraph product is canonically
isomorphic to `∀ u : U, G u`. -/
noncomputable def induceEquivPiOfIsClique {Γ : SimpleGraph V} (G : V → Type*) [∀ v, Group (G v)]
    {U : Set V} [Finite U] (hU : Γ.IsClique U) :
    GraphProduct (Γ.induce U) (fun u : U ↦ G u) ≃* ∀ u : U, G u :=
  have htop : Γ.induce U = ⊤ := (Γ.induce_eq_top).mpr hU
  (MonoidHom.toMulEquiv (monoHom htop.le) (monoHom htop.ge)
    (by ext u g; simp) (by ext u g; simp)).trans (topEquivPi (fun u : U ↦ G u))

end Specializations

end GraphProduct

end SimpleGraph
