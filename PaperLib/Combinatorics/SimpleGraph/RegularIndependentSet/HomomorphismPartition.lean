module

public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction

/-!
# Weighted Graph Homomorphisms and Biweighted Independent-Set Partition Functions

This module develops relational graph homomorphisms into general target relations (allowing
self-loops), biweighted and single-weighted partition functions, the looped-$K_2$ encoding of
biweighted independent sets, and exact closed-form evaluations on $K_{d, d}$.

## Main definitions

* `PaperLib.SimpleGraph.IsRelHom`, `PaperLib.SimpleGraph.homEquivIsRelHom`: relational
  homomorphisms `f : V → W` and equivalence with `G →g H` when `R = H.Adj`.
* `PaperLib.SimpleGraph.biweightedHomPartition`, `PaperLib.SimpleGraph.homPartition`:
  biweighted and single-weighted homomorphism partition functions.
* `PaperLib.SimpleGraph.indepTargetRel`, `PaperLib.SimpleGraph.biweightedIndepSum`:
  looped-$K_2$ target relation and biweighted independent-set partition function.

## Main results

* `PaperLib.SimpleGraph.biweightedHomPartition_eq_homPartition`,
  `PaperLib.SimpleGraph.homPartition_const_one`,
  `PaperLib.SimpleGraph.biweightedHomPartition_completeBipartiteGraph`: reductions and closed-form
  evaluation on `completeBipartiteGraph (Fin d) (Fin d)`.
* `PaperLib.SimpleGraph.biweightedIndepSum_same_eq_aeval_independencePolynomial`,
  `PaperLib.SimpleGraph.biweightedIndepSum_eq_biweightedHomPartition`,
  `PaperLib.SimpleGraph.biweightedIndepSum_completeBipartiteGraph`: realization via looped-$K_2$
  and exact formula $(1 + \mu)^d + (1 + \lambda)^d - 1$ on $K_{d,d}$.

## References

* J. Kahn, *An Entropy Approach to the Hard-Core Model on Bipartite Graphs*, Combinatorics,
  Probability and Computing (2001), `doi:10.1017/s0963548301004631`.
* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Series in Discrete
  Mathematics and Theoretical Computer Science (2004), `doi:10.1090/dimacs/063/07`.
* Y. Zhao, *The Bipartite Swapping Trick on Graph Homomorphisms*, SIAM Journal on Discrete
  Mathematics (2011), `doi:10.1137/100800415`.
* Y. Zhao, *Extremal Regular Graphs: Independent Sets and Graph Homomorphisms*, American
  Mathematical Monthly (2017), `doi:10.4169/amer.math.monthly.124.9.827`.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society (2012),
  `doi:10.1090/coll/060`.
* B. Bollobás, *Modern Graph Theory*, Springer (1998), `doi:10.1007/978-1-4612-0619-4`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section HomDefinitions

variable {V W : Type*}

/-- A map `f : V → W` is a relational homomorphism from `G : SimpleGraph V` to a target relation
`R : W → W → Prop` (modeling a graph on `W` possibly with self-loops) if adjacent vertices in `G`
map to `R`-related vertices in `W`. -/
@[expose] def IsRelHom (G : SimpleGraph V) (R : W → W → Prop) (f : V → W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → R (f u) (f v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRelHom`. -/
theorem isRelHom_def (G : SimpleGraph V) (R : W → W → Prop) (f : V → W) :
    IsRelHom G R f = ∀ ⦃u v : V⦄, G.Adj u v → R (f u) (f v) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsRelHom`. -/
@[grind =]
theorem isRelHom_iff {G : SimpleGraph V} {R : W → W → Prop} {f : V → W} :
    IsRelHom G R f ↔ ∀ ⦃u v : V⦄, G.Adj u v → R (f u) (f v) :=
  Iff.rfl

/-- When the target is a loopless `H : SimpleGraph W`, `SimpleGraph.Hom G H` (`G →g H`) is
canonically equivalent to `{f : V → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f}`. -/
@[expose] def homEquivIsRelHom (G : SimpleGraph V) (H : SimpleGraph W) :
    (G →g H) ≃ {f : V → W // IsRelHom G H.Adj f} where
  toFun φ := ⟨⇑φ, fun _ _ h ↦ φ.map_rel h⟩
  invFun f := ⟨f.val, fun h ↦ f.property h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.homEquivIsRelHom`. -/
theorem homEquivIsRelHom_def (G : SimpleGraph V) (H : SimpleGraph W) :
    homEquivIsRelHom G H =
      { toFun := fun φ ↦ ⟨⇑φ, fun _ _ h ↦ φ.map_rel h⟩
        invFun := fun f ↦ ⟨f.val, fun h ↦ f.property h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Underlying function of `PaperLib.SimpleGraph.homEquivIsRelHom`. -/
@[simp, grind =]
theorem coe_homEquivIsRelHom_apply (G : SimpleGraph V) (H : SimpleGraph W) (φ : G →g H) :
    (homEquivIsRelHom G H φ).val = (φ : V → W) := by
  rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.homEquivIsRelHom.symm`. -/
@[simp, grind =]
theorem coe_homEquivIsRelHom_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (f : {f : V → W // IsRelHom G H.Adj f}) (v : V) :
    ((homEquivIsRelHom G H).symm f) v = f.val v :=
  rfl

/-- Biweighted homomorphism partition function
$Z^{\Lambda_1, \Lambda_2}(G, R) = \sum_{f \in \mathrm{Hom}(G, R)}
\big(\prod_{u \in O} \Lambda_1(f(u))\big)\big(\prod_{e \in E} \Lambda_2(f(e))\big)$. -/
noncomputable def biweightedHomPartition [Fintype V] [Fintype W] (G : SimpleGraph V)
    (O E : Set V) (R : W → W → Prop) (Λ₁ Λ₂ : W → ℝ) : ℝ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (IsRelHom G R),
    (∏ u ∈ Finset.univ.filter (· ∈ O), Λ₁ (f u)) *
      (∏ e ∈ Finset.univ.filter (· ∈ E), Λ₂ (f e))

/-- Definitional unfolding of `PaperLib.SimpleGraph.biweightedHomPartition`. -/
theorem biweightedHomPartition_def [Fintype V] [Fintype W] (G : SimpleGraph V)
    (O E : Set V) (R : W → W → Prop) (Λ₁ Λ₂ : W → ℝ) :
    biweightedHomPartition G O E R Λ₁ Λ₂ =
      by
        classical
        exact ∑ f ∈ Finset.univ.filter (IsRelHom G R),
          (∏ u ∈ Finset.univ.filter (· ∈ O), Λ₁ (f u)) *
            (∏ e ∈ Finset.univ.filter (· ∈ E), Λ₂ (f e)) := by
  rfl

/-- Weighted homomorphism partition function
$Z^\Lambda(G, R) = \sum_{f \in \mathrm{Hom}(G, R)} \prod_{v \in V} \Lambda(f(v))$. -/
noncomputable def homPartition [Fintype V] [Fintype W] (G : SimpleGraph V)
    (R : W → W → Prop) (Λ : W → ℝ) : ℝ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (IsRelHom G R), ∏ v : V, Λ (f v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.homPartition`. -/
theorem homPartition_def [Fintype V] [Fintype W] (G : SimpleGraph V)
    (R : W → W → Prop) (Λ : W → ℝ) :
    homPartition G R Λ =
      by
        classical
        exact ∑ f ∈ Finset.univ.filter (IsRelHom G R), ∏ v : V, Λ (f v) := by
  rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.biweightedHomPartition` for nonnegative activities. -/
theorem biweightedHomPartition_nonneg [Fintype V] [Fintype W] (G : SimpleGraph V)
    (O E : Set V) (R : W → W → Prop) {Λ₁ Λ₂ : W → ℝ}
    (hΛ₁ : ∀ w, 0 ≤ Λ₁ w) (hΛ₂ : ∀ w, 0 ≤ Λ₂ w) :
    0 ≤ biweightedHomPartition G O E R Λ₁ Λ₂ := by
  classical
  rw [biweightedHomPartition_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hΛ₁ _) (Finset.prod_nonneg fun _ _ ↦ hΛ₂ _)

/-- Nonnegativity of `PaperLib.SimpleGraph.homPartition` for nonnegative activities. -/
theorem homPartition_nonneg [Fintype V] [Fintype W] (G : SimpleGraph V)
    (R : W → W → Prop) {Λ : W → ℝ} (hΛ : ∀ w, 0 ≤ Λ w) :
    0 ≤ homPartition G R Λ := by
  classical
  rw [homPartition_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hΛ _

/-- When `(O, E)` partitions `Set.univ` and `Λ₁ = Λ₂ = Λ`, `biweightedHomPartition` reduces to
`homPartition`. -/
theorem biweightedHomPartition_eq_homPartition [Fintype V] [Fintype W] (G : SimpleGraph V)
    {O E : Set V} (hdisj : Disjoint O E) (hcov : O ∪ E = Set.univ)
    (R : W → W → Prop) (Λ : W → ℝ) :
    biweightedHomPartition G O E R Λ Λ = homPartition G R Λ := by
  classical
  rw [biweightedHomPartition_def, homPartition_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hd : Disjoint (Finset.univ.filter (· ∈ O)) (Finset.univ.filter (· ∈ E)) :=
    Finset.disjoint_filter.mpr fun v _ hO hE ↦ Set.disjoint_left.mp hdisj hO hE
  have hu : Finset.univ.filter (· ∈ O) ∪ Finset.univ.filter (· ∈ E) = Finset.univ := by
    ext v
    have hv : v ∈ O ∨ v ∈ E := Set.mem_union _ _ _ |>.mp (hcov ▸ trivial)
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true] using hv
  rw [← Finset.prod_union hd, hu]

/-- At unit activities, `PaperLib.SimpleGraph.homPartition` equals the relational homomorphism
count. -/
@[simp]
theorem homPartition_const_one [Fintype V] [Fintype W] (G : SimpleGraph V) (R : W → W → Prop) :
    homPartition G R (fun _ ↦ (1 : ℝ)) = (Nat.card {f : V → W // IsRelHom G R f} : ℝ) := by
  classical
  rw [homPartition_def]
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Explicit evaluation of `biweightedHomPartition` on $K_{d,d}$ (`completeBipartiteGraph (Fin d)
(Fin d)`): conditioned on the left tuple `y : Fin d → W`, the `d` right vertices choose
independently among `z : W` compatible with all `y i`. -/
theorem biweightedHomPartition_completeBipartiteGraph [Fintype W] (d : ℕ)
    (R : W → W → Prop) (Λ₁ Λ₂ : W → ℝ) :
    biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
        (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂ =
      by
        classical
        exact ∑ y : Fin d → W,
          (∏ i : Fin d, Λ₁ (y i)) *
            (∑ z ∈ Finset.univ.filter (fun z : W ↦ ∀ i : Fin d, R (y i) z ∧ R z (y i)),
              Λ₂ z) ^ d := by
  classical
  rw [biweightedHomPartition_def]
  set G := completeBipartiteGraph (Fin d) (Fin d)
  have hO (inst : DecidablePred (· ∈ Set.range (Sum.inl : Fin d → Fin d ⊕ Fin d))) :
      @Finset.filter _ _ inst Finset.univ =
        (Finset.univ : Finset (Fin d)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; rcases x with i | j <;> simp
  have hE (inst : DecidablePred (· ∈ Set.range (Sum.inr : Fin d → Fin d ⊕ Fin d))) :
      @Finset.filter _ _ inst Finset.univ =
        (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; rcases x with i | j <;> simp
  simp_rw [hO, hE, Finset.prod_map]
  dsimp only [Function.Embedding.coeFn_mk]
  let eSum : ((Fin d ⊕ Fin d) → W) ≃ (Fin d → W) × (Fin d → W) :=
    Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) W
  trans ∑ p ∈ (Finset.univ : Finset ((Fin d → W) × (Fin d → W))).filter
      (fun p ↦ ∀ i j : Fin d, R (p.1 i) (p.2 j) ∧ R (p.2 j) (p.1 i)),
      (∏ i : Fin d, Λ₁ (p.1 i)) * (∏ j : Fin d, Λ₂ (p.2 j))
  · refine Finset.sum_bij (fun f _ ↦ eSum f) ?_ ?_ ?_ ?_
    · intro f hf
      have hrel := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j ↦ ?_⟩
      exact ⟨hrel (by simp [G, completeBipartiteGraph]), hrel (by simp [G, completeBipartiteGraph])⟩
    · intro f₁ _ f₂ _ heq
      exact eSum.injective heq
    · rintro ⟨y, z⟩ hp
      have hcond := (Finset.mem_filter.mp hp).2
      refine ⟨eSum.symm (y, z), Finset.mem_filter.mpr ⟨by simp, ?_⟩,
        eSum.apply_symm_apply _⟩
      rintro (i | i) (j | j) hadj
      · simp [G] at hadj
      · exact (hcond i j).1
      · exact (hcond j i).2
      · simp [G] at hadj
    · intro f _
      rfl
  rw [show (Finset.univ : Finset ((Fin d → W) × (Fin d → W))) = Finset.univ ×ˢ Finset.univ by
    ext p; simp]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let compat : Finset W := Finset.univ.filter fun z : W ↦ ∀ i : Fin d, R (y i) z ∧ R z (y i)
  have hinner :
      (∑ z : Fin d → W,
        if ∀ i j : Fin d, R (y i) (z j) ∧ R (z j) (y i) then
          (∏ i : Fin d, Λ₁ (y i)) * (∏ j : Fin d, Λ₂ (z j))
        else 0) =
      (∏ i : Fin d, Λ₁ (y i)) *
        ∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ compat), ∏ j : Fin d, Λ₂ (z j) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, compat]
    exact forall_comm
  rw [hinner, ← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HomDefinitions

section BiweightedIndep

variable {V : Type*}

/-- The looped-$K_2$ target relation on `Bool` encoding independent sets: `false` (unoccupied) has
a self-loop and is adjacent to `true` (occupied), while `true` has no self-loop. -/
@[expose] def indepTargetRel (a b : Bool) : Prop :=
  ¬ (a = true ∧ b = true)

/-- Definitional unfolding of `PaperLib.SimpleGraph.indepTargetRel`. -/
theorem indepTargetRel_def (a b : Bool) :
    indepTargetRel a b = ¬ (a = true ∧ b = true) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.indepTargetRel`. -/
@[simp, grind =]
theorem indepTargetRel_iff {a b : Bool} :
    indepTargetRel a b ↔ ¬ (a = true ∧ b = true) :=
  Iff.rfl

/-- Biweighted independent-set partition function
$\sum_{I \in \mathcal{I}(G)} \mu^{|I \cap O|} \lambda^{|I \cap E|}$. -/
noncomputable def biweightedIndepSum [Fintype V] (G : SimpleGraph V) (O E : Set V)
    (mu lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ (Finset.univ : Finset V).powerset.filter (fun I : Finset V ↦
    G.IsIndepSet (I : Set V)),
    mu ^ (I.filter (· ∈ O)).card * lam ^ (I.filter (· ∈ E)).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.biweightedIndepSum`. -/
theorem biweightedIndepSum_def [Fintype V] (G : SimpleGraph V) (O E : Set V) (mu lam : ℝ) :
    biweightedIndepSum G O E mu lam =
      by
        classical
        exact ∑ I ∈ (Finset.univ : Finset V).powerset.filter (fun I : Finset V ↦
          G.IsIndepSet (I : Set V)),
          mu ^ (I.filter (· ∈ O)).card * lam ^ (I.filter (· ∈ E)).card := by
  rfl

/-- When `(O, E)` partitions `Set.univ` and `mu = lam`, `biweightedIndepSum` equals
`Polynomial.aeval lam G.independencePolynomial`. -/
theorem biweightedIndepSum_same_eq_aeval_independencePolynomial [Fintype V] (G : SimpleGraph V)
    {O E : Set V} (hdisj : Disjoint O E) (hcov : O ∪ E = Set.univ) (lam : ℝ) :
    biweightedIndepSum G O E lam lam = Polynomial.aeval lam G.independencePolynomial := by
  classical
  rw [biweightedIndepSum_def, aeval_independencePolynomial_eq_sum_filter]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← pow_add]
  congr 1
  have hd : Disjoint (I.filter (· ∈ O)) (I.filter (· ∈ E)) :=
    Finset.disjoint_filter.mpr fun v _ hO hE ↦ Set.disjoint_left.mp hdisj hO hE
  have hu : I.filter (· ∈ O) ∪ I.filter (· ∈ E) = I := by
    ext v
    have hv : v ∈ O ∨ v ∈ E := (Set.mem_union v O E).mp (hcov ▸ trivial)
    by_cases hvI : v ∈ I <;> simp [hvI, hv]
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Realization of `biweightedIndepSum` as a special case of `biweightedHomPartition` into the
looped-$K_2$ target `indepTargetRel` on `Bool`. -/
theorem biweightedIndepSum_eq_biweightedHomPartition [Fintype V] (G : SimpleGraph V)
    (O E : Set V) (mu lam : ℝ) :
    biweightedIndepSum G O E mu lam =
      biweightedHomPartition G O E indepTargetRel
        (fun b ↦ if b then mu else 1) (fun b ↦ if b then lam else 1) := by
  classical
  rw [biweightedIndepSum_def, biweightedHomPartition_def]
  refine Finset.sum_bij (fun I _ ↦ fun v ↦ decide (v ∈ I)) ?_ ?_ ?_ ?_
  · intro I hI
    have hInd := (Finset.mem_filter.mp hI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj ⟨hu, hv⟩ ↦ ?_⟩
    have hu' : u ∈ (I : Set V) := of_decide_eq_true hu
    have hv' : v ∈ (I : Set V) := of_decide_eq_true hv
    exact hInd hu' hv' (G.ne_of_adj hadj) hadj
  · intro I₁ _ I₂ _ heq
    ext v
    have hv := congrFun heq v
    simpa using hv
  · intro f hf
    have hrel := (Finset.mem_filter.mp hf).2
    let I : Finset V := Finset.univ.filter fun v ↦ f v = true
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩
    · intro u hu v hv _ hadj
      simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hrel hadj ⟨hu, hv⟩
    · funext v
      simp [I]
  · intro I _
    congr 1
    · rw [← Finset.prod_filter, Finset.prod_const]
      congr 2
      ext u
      simp [and_comm]
    · rw [← Finset.prod_filter, Finset.prod_const]
      congr 2
      ext e
      simp [and_comm]

/-- Closed form `(1 + μ)^d + (1 + λ)^d - 1` of `PaperLib.SimpleGraph.biweightedIndepSum` on
`K_{d,d}`. -/
@[simp]
theorem biweightedIndepSum_completeBipartiteGraph (d : ℕ) (mu lam : ℝ) :
    biweightedIndepSum (completeBipartiteGraph (Fin d) (Fin d))
      (Set.range Sum.inl) (Set.range Sum.inr) mu lam =
      (1 + mu) ^ d + (1 + lam) ^ d - 1 := by
  classical
  rw [biweightedIndepSum_eq_biweightedHomPartition,
    biweightedHomPartition_completeBipartiteGraph]
  let y0 : Fin d → Bool := fun _ ↦ false
  have hy0 : (∏ i : Fin d, if y0 i = true then mu else (1 : ℝ)) *
      (∑ z ∈ Finset.univ.filter (fun z : Bool ↦
        ∀ i : Fin d, indepTargetRel (y0 i) z ∧ indepTargetRel z (y0 i)),
        if z = true then lam else 1) ^ d = (1 + lam) ^ d := by
    have hf : Finset.univ.filter (fun z : Bool ↦
        ∀ i : Fin d, indepTargetRel (y0 i) z ∧ indepTargetRel z (y0 i)) = Finset.univ := by
      ext z; cases z <;> simp [y0]
    rw [hf]
    have hsum : (∑ z : Bool, if z = true then lam else (1 : ℝ)) = 1 + lam := by
      simp [add_comm]
    simp only [y0, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul, hsum]
  by_cases hd0 : d = 0
  · subst hd0
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {y0} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim y y0
    rw [huniq, Finset.sum_singleton, hy0]
    ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0), hy0]
    have herase :
        ∑ y ∈ Finset.univ.erase y0,
          (∏ i : Fin d, if y i = true then mu else (1 : ℝ)) *
            (∑ z ∈ Finset.univ.filter (fun z : Bool ↦
              ∀ i : Fin d, indepTargetRel (y i) z ∧ indepTargetRel z (y i)),
              if z = true then lam else 1) ^ d =
        ∑ y ∈ Finset.univ.erase y0, ∏ i : Fin d, if y i = true then mu else (1 : ℝ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : y ≠ y0 := (Finset.mem_erase.mp hy).1
      have hex : ∃ i₀ : Fin d, y i₀ = true := by
        by_contra hall
        apply hne
        funext i
        cases hbi : y i
        · rfl
        · exact False.elim (hall ⟨i, hbi⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      have hf : Finset.univ.filter (fun z : Bool ↦
          ∀ i : Fin d, indepTargetRel (y i) z ∧ indepTargetRel z (y i)) = {false} := by
        ext z
        cases z
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Bool.true_eq_false, iff_false, not_forall]
          exact ⟨i₀, by simp [hi₀]⟩
      rw [hf, Finset.sum_singleton]
      simp
    rw [herase]
    have htot : (∑ y : Fin d → Bool, ∏ i : Fin d, if y i = true then mu else (1 : ℝ)) =
        (1 + mu) ^ d := by
      have hp := (Finset.prod_univ_sum (t := fun _ : Fin d ↦ (Finset.univ : Finset Bool))
        (f := fun _ (b : Bool) ↦ if b = true then mu else (1 : ℝ))).symm
      have hb : (∑ b : Bool, if b = true then mu else (1 : ℝ)) = 1 + mu := by
        simp [add_comm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hb, Fintype.piFinset_univ] at hp
      exact hp
    have hy0_mu : (∏ i : Fin d, if y0 i = true then mu else (1 : ℝ)) = 1 := by simp [y0]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d → Bool))
      (fun y ↦ ∏ i : Fin d, if y i = true then mu else (1 : ℝ)) (Finset.mem_univ y0)
    rw [htot, hy0_mu] at hsplit
    linarith

end BiweightedIndep

/-- Nontrivial witness on $K_{2,2}$: `biweightedIndepSum` at `(1, 1)` equals `7`, whereas on `⊥`
on `Fin 2 ⊕ Fin 2` it equals `16`. -/
private theorem biweightedIndepSum_completeBipartiteGraph_two_one_one :
    biweightedIndepSum (completeBipartiteGraph (Fin 2) (Fin 2))
      (Set.range Sum.inl) (Set.range Sum.inr) 1 1 = 7 := by
  rw [biweightedIndepSum_completeBipartiteGraph]
  norm_num

end PaperLib.SimpleGraph
