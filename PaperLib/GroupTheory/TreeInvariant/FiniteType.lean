module

public import PaperLib.GroupTheory.TreeInvariant.Topology

/-!
# Geometric Products and Groups of Finite Type

Develops geometric products `TreeAut.geometricProduct` ($K_n$), Šunić's level-stabilizer
geometric-product identity, finite-type subgroups `TreeAut.finiteTypeSubgroup` ($G_P$), and the
closure–regular-branch equivalence for self-similar groups, building on
`PaperLib.GroupTheory.TreeInvariant.Topology`.

## Main declarations

- `TreeAut.geometricProduct`, `TreeAut.geometricProduct_def`, `TreeAut.mem_geometricProduct_iff`,
  `TreeAut.geometricProduct_mono`, `TreeAut.geometricProduct_zero`,
  `TreeAut.geometricProduct_one_eq_branchingProduct`, `TreeAut.geometricProduct_add`,
  `TreeAut.geometricProduct_succ`, `TreeAut.geometricProduct_top`,
  `TreeAut.isClosed_geometricProduct`, `TreeAut.geometricProductMulEquiv`,
  `TreeAut.relIndex_geometricProduct_ne_zero`, `TreeAut.levelStabilizer_eq_geometricProduct`
- `TreeAut.finiteTypeSubgroup`, `TreeAut.finiteTypeSubgroup_def`,
  `TreeAut.mem_finiteTypeSubgroup_iff`, `TreeAut.finiteTypeSubgroup_mono`,
  `TreeAut.finiteTypeSubgroup_zero`, `TreeAut.finiteTypeSubgroup_top`,
  `TreeAut.finiteTypeSubgroup_bot_of_one_le`, `TreeAut.isClosed_finiteTypeSubgroup`,
  `TreeAut.isSelfSimilar_finiteTypeSubgroup`,
  `TreeAut.finiteTypeSubgroup_one_eq_iteratedWreathSubgroup`,
  `TreeAut.iteratedWreathSubgroup_eq_finiteTypeSubgroup`,
  `TreeAut.branchingProduct_levelStabilizer_le_of_finiteTypeSubgroup`,
  `TreeAut.levelStabilizer_le_branchingProduct_of_finiteTypeSubgroup`,
  `TreeAut.isRegularBranchOver_finiteTypeSubgroup_levelStabilizer`,
  `TreeAut.topologicalClosure_eq_finiteTypeSubgroup_of_isSelfSimilar`
- `TreeAut.nonSelfSimilarElem_mem_geometricProduct_zpowers`,
  `TreeAut.Fin2.odometer_notMem_geometricProduct_one`,
  `TreeAut.not_isRegularBranch_finiteTypeSubgroup_bot_fin2`,
  `TreeAut.Fin2.isRegularBranchOver_finiteTypeSubgroup_zpowers`,
  `TreeAut.Fin2.nonSelfSimilarElem_notMem_finiteTypeSubgroup_zpowers`,
  `TreeAut.Fin2.finiteTypeSubgroup_zpowers_ne_iteratedWreathSubgroup`

## References

* Santiago Radi, *Branch iterated Galois groups with positive fixed-point proportion and
  positive Hausdorff dimension*, arXiv:2602.13428 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TreeAut

/-! ### 1. Geometric Products and Level-Stabilizer Identities -/

section GeometricProducts

variable {X : Type*}

private theorem fix_vector_of_mem_levelStabilizer {n : ℕ} {g : TreeAut X}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) n) (v : List.Vector X n) :
    g v.toList = v.toList :=
  (mem_levelStabilizer_iff_forall_length_eq.mp hg).2 v.toList v.toList_length

/-- Depth-$n$ geometric product $K_n = \{g \in \mathrm{St}_{\mathrm{Aut}(X^*)}(n) \mid
\forall v \in X^n,\; g|_v \in K\}$ associated to a subgroup $K \le \mathrm{Aut}(X^*)$. -/
def geometricProduct (K : Subgroup (TreeAut X)) (n : ℕ) : Subgroup (TreeAut X) where
  carrier := {g | g ∈ levelStabilizer ⊤ n ∧ ∀ v : List.Vector X n, g.restrict v.toList ∈ K}
  one_mem' := ⟨Subgroup.one_mem _, fun v ↦ by rw [one_restrict]; exact K.one_mem⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨Subgroup.mul_mem _ hg₁.1 hg₂.1, fun v ↦ by
    rw [restrict_mul, fix_vector_of_mem_levelStabilizer hg₂.1 v]
    exact K.mul_mem (hg₁.2 v) (hg₂.2 v)⟩
  inv_mem' {g} hg := ⟨Subgroup.inv_mem _ hg.1, fun v ↦ by
    rw [restrict_inv, fix_vector_of_mem_levelStabilizer (Subgroup.inv_mem _ hg.1) v]
    exact K.inv_mem (hg.2 v)⟩

/-- Definitional unfolding of `TreeAut.geometricProduct K n`. -/
theorem geometricProduct_def (K : Subgroup (TreeAut X)) (n : ℕ) :
    (geometricProduct K n : Set (TreeAut X)) =
      {g | g ∈ levelStabilizer ⊤ n ∧ ∀ v : List.Vector X n, g.restrict v.toList ∈ K} :=
  rfl

/-- Membership characterization for `TreeAut.geometricProduct K n`. -/
@[simp, grind =]
theorem mem_geometricProduct_iff {K : Subgroup (TreeAut X)} {n : ℕ} {g : TreeAut X} :
    g ∈ geometricProduct K n ↔
      g ∈ levelStabilizer ⊤ n ∧ ∀ v : List.Vector X n, g.restrict v.toList ∈ K :=
  Iff.rfl

/-- Geometric products are monotone in the subgroup `K`. -/
theorem geometricProduct_mono {K L : Subgroup (TreeAut X)} (hKL : K ≤ L) (n : ℕ) :
    geometricProduct K n ≤ geometricProduct L n :=
  fun _ hg ↦ ⟨hg.1, fun v ↦ hKL (hg.2 v)⟩

/-- At depth `0`, `geometricProduct K 0` equals `K`. -/
@[simp, grind =]
theorem geometricProduct_zero (K : Subgroup (TreeAut X)) : geometricProduct K 0 = K := by
  ext g
  rw [mem_geometricProduct_iff, levelStabilizer_zero, and_iff_right (Subgroup.mem_top g)]
  refine ⟨fun h ↦ by simpa using h ⟨[], rfl⟩, fun hg v ↦ ?_⟩
  have hv : v.toList = [] := List.length_eq_zero_iff.mp v.toList_length
  rwa [hv, restrict_nil]

/-- At depth `1`, `geometricProduct K 1` equals `branchingProduct K`. -/
@[simp, grind =]
theorem geometricProduct_one_eq_branchingProduct (K : Subgroup (TreeAut X)) :
    geometricProduct K 1 = branchingProduct K := by
  ext g
  rw [mem_geometricProduct_iff, mem_branchingProduct_iff]
  refine and_congr_right' ⟨fun h x ↦ h (List.Vector.singletonEquiv x), fun h v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := List.Vector.singletonEquiv.surjective v
  exact h x

/-- Iterated geometric product law:
`geometricProduct K (m + n) = geometricProduct (geometricProduct K n) m`. -/
theorem geometricProduct_add (K : Subgroup (TreeAut X)) (m n : ℕ) :
    geometricProduct K (m + n) = geometricProduct (geometricProduct K n) m := by
  ext g
  simp only [mem_geometricProduct_iff, mem_levelStabilizer_top_add_iff]
  refine ⟨fun ⟨⟨hgm, hgn⟩, hsec⟩ ↦ ⟨hgm, fun v ↦ ⟨hgn v, fun w ↦ ?_⟩⟩,
    fun ⟨hgm, hsec⟩ ↦ ⟨⟨hgm, fun v ↦ (hsec v).1⟩, fun z ↦ ?_⟩⟩
  · rw [← restrict_append]
    exact hsec ⟨v.toList ++ w.toList, by simp⟩
  · let v : List.Vector X m := ⟨z.toList.take m, by simp⟩
    let w : List.Vector X n := ⟨z.toList.drop m, by simp⟩
    have hz : z.toList = v.toList ++ w.toList := (List.take_append_drop m z.toList).symm
    rw [hz, restrict_append]
    exact (hsec v).2 w

/-- Recursive step for geometric products:
`geometricProduct K (n + 1) = branchingProduct (geometricProduct K n)`. -/
theorem geometricProduct_succ (K : Subgroup (TreeAut X)) (n : ℕ) :
    geometricProduct K (n + 1) = branchingProduct (geometricProduct K n) := by
  rw [Nat.add_comm n 1, geometricProduct_add, geometricProduct_one_eq_branchingProduct]

/-- The depth-`n` geometric product of `⊤` equals `levelStabilizer ⊤ n`. -/
@[simp, grind =]
theorem geometricProduct_top (n : ℕ) :
    geometricProduct (⊤ : Subgroup (TreeAut X)) n = levelStabilizer ⊤ n := by
  ext g; simp

/-- If `K` is closed in `TreeAut X`, then `geometricProduct K n` is closed in `TreeAut X`. -/
theorem isClosed_geometricProduct {K : Subgroup (TreeAut X)}
    (hK : IsClosed (K : Set (TreeAut X))) (n : ℕ) :
    IsClosed (geometricProduct K n : Set (TreeAut X)) := by
  have hset : (geometricProduct K n : Set (TreeAut X)) =
      (levelStabilizer (⊤ : Subgroup (TreeAut X)) n : Set (TreeAut X)) ∩
        ⋂ v : List.Vector X n,
          (fun g : TreeAut X ↦ g.restrict v.toList) ⁻¹' (K : Set (TreeAut X)) := by
    ext g; simp
  exact hset ▸ (isClosed_levelStabilizer_top n).inter
    (isClosed_iInter fun v ↦ hK.preimage (continuous_restrict v.toList))

/-- Canonical lift assembling a family of depth-`n` sections `List.Vector X n → TreeAut X` into
an element of `levelStabilizer ⊤ n`. -/
def geometricProductLift : ∀ n : ℕ, (List.Vector X n → TreeAut X) → TreeAut X
  | 0, f => f ⟨[], rfl⟩
  | n + 1, f => wreathMk 1 (fun x ↦ geometricProductLift n (fun v ↦ f (x ::ᵥ v)))

/-- Every `geometricProductLift n f` fixes level `n`. -/
theorem geometricProductLift_mem_levelStabilizer (n : ℕ)
    (f : List.Vector X n → TreeAut X) :
    geometricProductLift n f ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    suffices geometricProductLift (n + 1) f ∈
        levelStabilizer (⊤ : Subgroup (TreeAut X)) (1 + n) by
      rwa [Nat.add_comm 1 n] at this
    rw [mem_levelStabilizer_top_add_iff]
    refine ⟨mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, firstLevelPerm_wreathMk _ _⟩,
      fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := List.Vector.singletonEquiv.surjective v
    rw [List.Vector.toList_singletonEquiv, restrict_singleton, geometricProductLift,
      restrictLetter_wreathMk]
    exact ih _

/-- The depth-`n` section of `geometricProductLift n f` at `v` recovers `f v`. -/
@[simp, grind =]
theorem restrict_geometricProductLift (n : ℕ) (f : List.Vector X n → TreeAut X)
    (v : List.Vector X n) : (geometricProductLift n f).restrict v.toList = f v := by
  induction n with
  | zero =>
    have hv : v = ⟨[], rfl⟩ := Subtype.ext (List.length_eq_zero_iff.mp v.toList_length)
    subst hv; simp [geometricProductLift]
  | succ n ih =>
    obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
    rw [List.Vector.toList_cons, restrict_cons, geometricProductLift, restrictLetter_wreathMk, ih]

/-- Lifting the depth-`n` sections of `g ∈ levelStabilizer ⊤ n` reconstructs `g`. -/
theorem geometricProductLift_restrict_eq {n : ℕ} {g : TreeAut X}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) n) :
    geometricProductLift n (fun v ↦ g.restrict v.toList) = g := by
  induction n generalizing g with
  | zero => simp [geometricProductLift]
  | succ n ih =>
    have hg1 : g.firstLevelPerm = 1 :=
      (mem_levelStabilizer_one_iff.mp (levelStabilizer_antitone ⊤ (by omega) hg)).2
    have hadd : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) (1 + n) :=
      Nat.add_comm n 1 ▸ hg
    have hgsec := (mem_levelStabilizer_top_add_iff 1 n g).mp hadd
    conv_rhs => rw [← wreathMk_firstLevelPerm_restrictLetter g, hg1]
    refine congrArg (wreathMk 1) (funext fun x ↦ ?_)
    have hsec : ∀ v : List.Vector X n, g.restrict (x ::ᵥ v).toList =
        (g.restrictLetter x).restrict v.toList := fun v ↦ by
      rw [List.Vector.toList_cons, restrict_cons]
    simp_rw [hsec]
    have hx := hgsec.2 (List.Vector.singletonEquiv x)
    rw [List.Vector.toList_singletonEquiv, restrict_singleton] at hx
    exact ih hx

/-- Canonical group isomorphism $K_n \xrightarrow{\sim} K^{X^n}$ sending
$g \mapsto (v \mapsto g|_v)$. -/
def geometricProductMulEquiv (K : Subgroup (TreeAut X)) (n : ℕ) :
    geometricProduct K n ≃* (List.Vector X n → K) where
  toFun g v := ⟨g.val.restrict v.toList, g.property.2 v⟩
  invFun f := ⟨geometricProductLift n (fun v ↦ (f v).val),
    ⟨geometricProductLift_mem_levelStabilizer n _, fun v ↦ by
      rw [restrict_geometricProductLift]; exact (f v).property⟩⟩
  left_inv g := Subtype.ext (geometricProductLift_restrict_eq g.property.1)
  right_inv f := funext fun v ↦ Subtype.ext (restrict_geometricProductLift n _ v)
  map_mul' g₁ g₂ := funext fun v ↦ Subtype.ext <| by
    change (g₁.val * g₂.val).restrict v.toList = g₁.val.restrict v.toList * g₂.val.restrict v.toList
    rw [restrict_mul, fix_vector_of_mem_levelStabilizer g₂.property.1 v]

/-- Forward evaluation of `geometricProductMulEquiv K n` at `v : List.Vector X n`. -/
@[simp, grind =]
theorem geometricProductMulEquiv_apply_coe (K : Subgroup (TreeAut X)) (n : ℕ)
    (g : geometricProduct K n) (v : List.Vector X n) :
    ((geometricProductMulEquiv K n g v : K) : TreeAut X) = g.val.restrict v.toList := rfl

/-- Inverse evaluation of `geometricProductMulEquiv K n` at `v : List.Vector X n` has section
`f v`. -/
@[simp, grind =]
theorem restrict_geometricProductMulEquiv_symm (K : Subgroup (TreeAut X)) (n : ℕ)
    (f : List.Vector X n → K) (v : List.Vector X n) :
    ((geometricProductMulEquiv K n).symm f : TreeAut X).restrict v.toList = (f v).val :=
  restrict_geometricProductLift n (fun u ↦ (f u).val) v

/-- If `branchingProduct K ≤ K`, then `geometricProduct K n ≤ K` for every `n : ℕ`. -/
theorem geometricProduct_le_of_branchingProduct_le {K : Subgroup (TreeAut X)}
    (hK : branchingProduct K ≤ K) (n : ℕ) : geometricProduct K n ≤ K := by
  induction n with
  | zero => rw [geometricProduct_zero]
  | succ n ih =>
    rw [geometricProduct_succ]
    have hmono : branchingProduct (geometricProduct K n) ≤ branchingProduct K :=
      fun _ hg ↦ ⟨hg.1, fun x ↦ ih (hg.2 x)⟩
    exact hmono.trans hK

/-- Over a finite alphabet `X`, if `G` is self-similar and `K` has finite relative index in `G`,
then `geometricProduct K n` has finite relative index in `G` for every `n : ℕ`. -/
theorem relIndex_geometricProduct_ne_zero [Finite X] {G K : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (hidx : K.relIndex G ≠ 0) (n : ℕ) :
    (geometricProduct K n).relIndex G ≠ 0 := by
  classical
  let L := levelStabilizer G n
  have hLG : L ≤ G := levelStabilizer_le G n
  have hKfin : (K.subgroupOf G).FiniteIndex := ⟨hidx⟩
  have hfinQ : Finite (G ⧸ K.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
  let φ : L →* (List.Vector X n → G) :=
    { toFun := fun g v ↦ ⟨g.val.restrict v.toList, hG g.val g.property.1 v.toList⟩
      map_one' := funext fun v ↦ Subtype.ext (one_restrict v.toList)
      map_mul' := fun g₁ g₂ ↦ funext fun v ↦ Subtype.ext <| by
        change (g₁.val * g₂.val).restrict v.toList =
            g₁.val.restrict v.toList * g₂.val.restrict v.toList
        rw [restrict_mul,
          fix_vector_of_mem_levelStabilizer (levelStabilizer_mono le_top n g₂.property) v] }
  let P : Subgroup (List.Vector X n → G) := Subgroup.pi Set.univ fun _ ↦ K.subgroupOf G
  have hcomap : P.comap φ = (geometricProduct K n).subgroupOf L := by
    ext g
    simp only [Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_true_left,
      Subgroup.mem_subgroupOf, mem_geometricProduct_iff, φ, P]
    exact ⟨fun h ↦ ⟨levelStabilizer_mono le_top n g.property, h⟩, fun h ↦ h.2⟩
  let q : L ⧸ (geometricProduct K n).subgroupOf L → (List.Vector X n → G ⧸ K.subgroupOf G) :=
    Quotient.lift (fun g v ↦ QuotientGroup.mk (φ g v)) fun g₁ g₂ hrel ↦ funext fun v ↦ by
      have hrel' : g₁⁻¹ * g₂ ∈ (geometricProduct K n).subgroupOf L :=
        QuotientGroup.leftRel_apply.mp hrel
      rw [← hcomap, Subgroup.mem_comap, Subgroup.mem_pi] at hrel'
      exact QuotientGroup.eq.mpr (by simpa [map_mul, map_inv] using hrel' v (Set.mem_univ v))
  have hq_inj : Function.Injective q := by
    intro x y hxy
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep y
    refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
    rw [← hcomap, Subgroup.mem_comap, Subgroup.mem_pi]
    intro v _
    have hv := QuotientGroup.eq.mp (congrFun hxy v)
    simpa [map_mul, map_inv] using hv
  have : Finite (List.Vector X n → (G ⧸ K.subgroupOf G)) := Pi.finite
  have : Finite (L ⧸ (geometricProduct K n).subgroupOf L) := Finite.of_injective q hq_inj
  have : ((geometricProduct K n).subgroupOf L).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hmul : (geometricProduct K n ⊓ L).relIndex G ≠ 0 := by
    rw [← Subgroup.relIndex_mul_relIndex (geometricProduct K n ⊓ L) L G inf_le_right hLG,
      Subgroup.inf_relIndex_right]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero (relIndex_levelStabilizer_ne_zero G n)
  exact fun h0 ↦
    hmul (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left G inf_le_left))

/-- **Šunić's level-stabilizer geometric product identity**: if `G` is self-similar, `K ≤ G`,
`branchingProduct K ≤ K`, and `levelStabilizer G m ≤ K`, then
`levelStabilizer G n = geometricProduct (levelStabilizer G m) (n - m)` for all `n ≥ m`. -/
theorem levelStabilizer_eq_geometricProduct {G K : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (hKG : K ≤ G) (hbp : branchingProduct K ≤ K) {m : ℕ}
    (hmK : levelStabilizer G m ≤ K) {n : ℕ} (hmn : m ≤ n) :
    levelStabilizer G n = geometricProduct (levelStabilizer G m) (n - m) := by
  have hn_eq : n = (n - m) + m := by omega
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [hn_eq] at hg
    obtain ⟨hgnm, hsec⟩ := (hG.mem_levelStabilizer_add_iff (n - m) m).mp hg
    exact ⟨⟨Subgroup.mem_top g, hgnm.2⟩, hsec⟩
  · rw [mem_geometricProduct_iff] at hg
    have hgG : g ∈ G := hKG (geometricProduct_le_of_branchingProduct_le hbp (n - m)
      ((geometricProduct_mono hmK (n - m)) hg))
    have hg_top : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) ((n - m) + m) :=
      (mem_levelStabilizer_top_add_iff (n - m) m g).mpr
        ⟨hg.1, fun v ↦ ⟨Subgroup.mem_top _, (hg.2 v).2⟩⟩
    exact ⟨hgG, hn_eq ▸ hg_top.2⟩

end GeometricProducts

/-! ### 2. Groups of Finite Type and Closure–Regular-Branch Equivalence -/

section FiniteTypeSubgroups

variable {X : Type*}

/-- Subgroup of finite type $G_P = \{g \in \mathrm{Aut}(X^*) \mid \forall v \in X^*,\;
\mathrm{res}_D(g|_v) \in P\} \le \mathrm{Aut}(X^*)$ defined by a pattern subgroup
$P \le \mathrm{Aut}(X^{[D]})$. -/
def finiteTypeSubgroup {D : ℕ} (P : Subgroup (TruncatedTreeAut X D)) : Subgroup (TreeAut X) where
  carrier := {g | ∀ v : List X, TreeAut.truncHom D (g.restrict v) ∈ P}
  one_mem' v := by rw [one_restrict, map_one]; exact P.one_mem
  mul_mem' {g₁ g₂} hg₁ hg₂ v := by
    rw [restrict_mul, map_mul]; exact P.mul_mem (hg₁ (g₂ v)) (hg₂ v)
  inv_mem' {g} hg v := by
    rw [restrict_inv, map_inv]; exact P.inv_mem (hg (g⁻¹ v))

/-- Definitional unfolding of `TreeAut.finiteTypeSubgroup P`. -/
theorem finiteTypeSubgroup_def {D : ℕ} (P : Subgroup (TruncatedTreeAut X D)) :
    (finiteTypeSubgroup P : Set (TreeAut X)) =
      {g | ∀ v : List X, TreeAut.truncHom D (g.restrict v) ∈ P} :=
  rfl

/-- Membership characterization for `TreeAut.finiteTypeSubgroup P`. -/
@[simp, grind =]
theorem mem_finiteTypeSubgroup_iff {D : ℕ} {P : Subgroup (TruncatedTreeAut X D)}
    {g : TreeAut X} :
    g ∈ finiteTypeSubgroup P ↔ ∀ v : List X, TreeAut.truncHom D (g.restrict v) ∈ P :=
  Iff.rfl

/-- Finite-type subgroups are monotone in the pattern subgroup `P`. -/
theorem finiteTypeSubgroup_mono {D : ℕ} {P Q : Subgroup (TruncatedTreeAut X D)} (hPQ : P ≤ Q) :
    finiteTypeSubgroup P ≤ finiteTypeSubgroup Q :=
  fun _ hg v ↦ hPQ (hg v)

/-- At depth `D = 0`, `finiteTypeSubgroup P` equals `⊤`. -/
@[simp, grind =]
theorem finiteTypeSubgroup_zero (P : Subgroup (TruncatedTreeAut X 0)) :
    finiteTypeSubgroup P = ⊤ := by
  ext g
  refine ⟨fun _ ↦ Subgroup.mem_top g, fun _ v ↦ ?_⟩
  rw [Subsingleton.elim (TreeAut.truncHom 0 (g.restrict v)) 1]
  exact P.one_mem

/-- For the trivial pattern constraint `P = ⊤`, `finiteTypeSubgroup ⊤ = ⊤`. -/
@[simp, grind =]
theorem finiteTypeSubgroup_top (D : ℕ) :
    finiteTypeSubgroup (⊤ : Subgroup (TruncatedTreeAut X D)) = ⊤ := by
  ext g; simp

/-- At positive depth `1 ≤ D`, `finiteTypeSubgroup (⊥ : Subgroup (TruncatedTreeAut X D))` equals
`⊥`. -/
theorem finiteTypeSubgroup_bot_of_one_le {D : ℕ} (hD : 1 ≤ D) :
    finiteTypeSubgroup (⊥ : Subgroup (TruncatedTreeAut X D)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  refine TreeAut.ext fun w ↦ ?_
  induction w generalizing g with
  | nil => simp
  | cons x w ih =>
    have h1 : TreeAut.truncHom 1 g = 1 := by
      have hD0 := hg []
      rw [restrict_nil, Subgroup.mem_bot] at hD0
      rw [← TruncatedTreeAut.castLE_truncHom hD g, hD0, map_one]
    have hfirst : g.firstLevelPerm = 1 := by
      simpa using congrArg TruncatedTreeAut.firstLevelPerm h1
    rw [apply_cons, hfirst, Equiv.Perm.one_apply]
    exact congrArg (x :: ·) (ih (fun v ↦ by simpa [restrict_cons] using hg (x :: v)))

/-- Every finite-type subgroup `finiteTypeSubgroup P` is closed in `TreeAut X`. -/
theorem isClosed_finiteTypeSubgroup {D : ℕ} (P : Subgroup (TruncatedTreeAut X D)) :
    IsClosed (finiteTypeSubgroup P : Set (TreeAut X)) := by
  have hset : (finiteTypeSubgroup P : Set (TreeAut X)) =
      ⋂ v : List X, (fun g : TreeAut X ↦ TreeAut.truncHom D (g.restrict v)) ⁻¹'
        (P : Set (TruncatedTreeAut X D)) := by
    ext g; simp
  exact hset ▸ isClosed_iInter fun v ↦
    (isClosed_discrete _).preimage ((continuous_truncHom D).comp (continuous_restrict v))

/-- Every finite-type subgroup `finiteTypeSubgroup P` is self-similar. -/
theorem isSelfSimilar_finiteTypeSubgroup {D : ℕ} (P : Subgroup (TruncatedTreeAut X D)) :
    IsSelfSimilar (finiteTypeSubgroup P) :=
  fun _ hg v w ↦ by simpa [restrict_append] using hg (v ++ w)

/-- At depth `D = 1`, `finiteTypeSubgroup P` coincides with the iterated wreath subgroup
`iteratedWreathSubgroup X (P.map TruncatedTreeAut.depthOneMulEquiv.toMonoidHom)`. -/
theorem finiteTypeSubgroup_one_eq_iteratedWreathSubgroup
    (P : Subgroup (TruncatedTreeAut X 1)) :
    finiteTypeSubgroup P =
      iteratedWreathSubgroup X (P.map TruncatedTreeAut.depthOneMulEquiv.toMonoidHom) := by
  ext g
  simp only [mem_finiteTypeSubgroup_iff, mem_iteratedWreathSubgroup_iff, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  refine forall_congr' fun v ↦ ⟨fun h ↦ ⟨TreeAut.truncHom 1 (g.restrict v), h, by simp⟩,
    fun ⟨p, hp, hpeq⟩ ↦ ?_⟩
  have hpeq' : TruncatedTreeAut.depthOneMulEquiv p =
      TruncatedTreeAut.depthOneMulEquiv (TreeAut.truncHom 1 (g.restrict v)) := by
    simpa using hpeq
  exact TruncatedTreeAut.depthOneMulEquiv.injective hpeq' ▸ hp

/-- At depth `D = 1`, `iteratedWreathSubgroup X H` coincides with
`finiteTypeSubgroup (H.comap TruncatedTreeAut.depthOneMulEquiv.toMonoidHom)`. -/
theorem iteratedWreathSubgroup_eq_finiteTypeSubgroup (H : Subgroup (Equiv.Perm X)) :
    iteratedWreathSubgroup X H =
      finiteTypeSubgroup (H.comap TruncatedTreeAut.depthOneMulEquiv.toMonoidHom) := by
  ext g; simp

/-- For a finite-type subgroup `G = finiteTypeSubgroup P` of depth `1 ≤ D`, the branching product
of `levelStabilizer G (D - 1)` is contained in `levelStabilizer G (D - 1)`. -/
theorem branchingProduct_levelStabilizer_le_of_finiteTypeSubgroup {D : ℕ} (hD : 1 ≤ D)
    (P : Subgroup (TruncatedTreeAut X D)) :
    branchingProduct (levelStabilizer (finiteTypeSubgroup P) (D - 1)) ≤
      levelStabilizer (finiteTypeSubgroup P) (D - 1) := by
  set G := finiteTypeSubgroup P
  have hD_eq : 1 + (D - 1) = D := by omega
  intro g ⟨hg1, hgsec⟩
  have hgD_top : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) D := by
    rw [← hD_eq, mem_levelStabilizer_top_add_iff]
    refine ⟨hg1, fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := List.Vector.singletonEquiv.surjective v
    exact ⟨Subgroup.mem_top _, (hgsec x).2⟩
  have hgDm1_top : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) (D - 1) :=
    levelStabilizer_antitone ⊤ (by omega) hgD_top
  refine ⟨fun v ↦ ?_, hgDm1_top.2⟩
  rcases v with _ | ⟨x, w⟩
  · rw [restrict_nil, (mem_levelStabilizer_iff_truncHom.mp hgD_top).2]
    exact P.one_mem
  · rw [restrict_cons]
    exact (hgsec x).1 w

/-- For any self-similar subgroup `G` and `1 ≤ D`, `levelStabilizer G D` is contained in
`branchingProduct (levelStabilizer G (D - 1))`. -/
theorem IsSelfSimilar.levelStabilizer_le_branchingProduct {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) {D : ℕ} (hD : 1 ≤ D) :
    levelStabilizer G D ≤ branchingProduct (levelStabilizer G (D - 1)) := by
  have hD_eq : 1 + (D - 1) = D := by omega
  intro g hg
  rw [← hD_eq, hG.mem_levelStabilizer_add_iff 1 (D - 1)] at hg
  refine ⟨⟨Subgroup.mem_top g, hg.1.2⟩, fun x ↦ ?_⟩
  have hx := hg.2 (List.Vector.singletonEquiv x)
  rwa [List.Vector.toList_singletonEquiv, restrict_singleton] at hx

/-- For a finite-type subgroup `G = finiteTypeSubgroup P` of depth `1 ≤ D`,
`levelStabilizer G D` is contained in `branchingProduct (levelStabilizer G (D - 1))`. -/
theorem levelStabilizer_le_branchingProduct_of_finiteTypeSubgroup {D : ℕ} (hD : 1 ≤ D)
    (P : Subgroup (TruncatedTreeAut X D)) :
    levelStabilizer (finiteTypeSubgroup P) D ≤
      branchingProduct (levelStabilizer (finiteTypeSubgroup P) (D - 1)) :=
  (isSelfSimilar_finiteTypeSubgroup P).levelStabilizer_le_branchingProduct hD

/-- Over a finite alphabet `X`, a level-transitive finite-type subgroup `finiteTypeSubgroup P`
of depth `1 ≤ D` is regular branch over its `(D - 1)`-th level stabilizer. -/
theorem isRegularBranchOver_finiteTypeSubgroup_levelStabilizer [Finite X] {D : ℕ} (hD : 1 ≤ D)
    (P : Subgroup (TruncatedTreeAut X D))
    (htrans : IsLevelTransitive (finiteTypeSubgroup P)) :
    IsRegularBranchOver (finiteTypeSubgroup P)
      (levelStabilizer (finiteTypeSubgroup P) (D - 1)) := by
  set G := finiteTypeSubgroup P
  set K := levelStabilizer G (D - 1)
  have hbp := branchingProduct_levelStabilizer_le_of_finiteTypeSubgroup hD P
  have hD_bp := levelStabilizer_le_branchingProduct_of_finiteTypeSubgroup hD P
  have hKG : K ≤ G := levelStabilizer_le G (D - 1)
  have hidxD : (levelStabilizer G D).relIndex G ≠ 0 := relIndex_levelStabilizer_ne_zero G D
  have hidx_bp : (branchingProduct K).relIndex K ≠ 0 := by
    intro h0
    have hdvd : (branchingProduct K).relIndex K ∣ (levelStabilizer G D).relIndex G :=
      (Subgroup.relIndex_dvd_of_le_left K hD_bp).trans
        (dvd_of_mul_right_eq (K.relIndex G)
          (Subgroup.relIndex_mul_relIndex (levelStabilizer G D) K G (hD_bp.trans hbp) hKG))
    exact hidxD (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  exact ⟨htrans, hKG, instNormalLevelStabilizerSubgroupOf G (D - 1),
    relIndex_levelStabilizer_ne_zero G (D - 1), hbp, hidx_bp⟩

/-- **Šunić's closure theorem for self-similar regular branch groups**: if `G` is self-similar and
regular branch over `K` with `levelStabilizer G (D - 1) ≤ K` for some `1 ≤ D`, then
`G.topologicalClosure = finiteTypeSubgroup (G.map (TreeAut.truncHom D))`. -/
theorem topologicalClosure_eq_finiteTypeSubgroup_of_isSelfSimilar
    {G K : Subgroup (TreeAut X)} {D : ℕ} (hD : 1 ≤ D)
    (hss : IsSelfSimilar G) (hbr : IsRegularBranchOver G K)
    (hDK : levelStabilizer G (D - 1) ≤ K) :
    G.topologicalClosure = finiteTypeSubgroup (G.map (TreeAut.truncHom D)) := by
  set P := G.map (TreeAut.truncHom D)
  set F := finiteTypeSubgroup P
  have hGF : G ≤ F := fun g hg v ↦ ⟨g.restrict v, hss g hg v, rfl⟩
  refine le_antisymm (Subgroup.topologicalClosure_minimal G hGF (isClosed_finiteTypeSubgroup P))
    fun g hg ↦ mem_topologicalClosure_subgroup_iff.mpr fun n ↦ ?_
  have hD_eq : D - (D - 1) = 1 := by omega
  have hstab_D : levelStabilizer G D = branchingProduct (levelStabilizer G (D - 1)) := by
    rw [← geometricProduct_one_eq_branchingProduct]
    simpa [hD_eq] using
      levelStabilizer_eq_geometricProduct hss hbr.le hbr.branchingProduct_le hDK (Nat.sub_le D 1)
  have happrox : ∀ m : ℕ, ∀ f ∈ F, TreeAut.truncHom m f ∈ G.map (TreeAut.truncHom m) := by
    intro m
    induction m with
    | zero => exact fun _ _ ↦ ⟨1, G.one_mem, Subsingleton.elim _ _⟩
    | succ m ih =>
      intro f hf
      by_cases hmD : m + 1 ≤ D
      · obtain ⟨h₀, hh₀G, hh₀⟩ := hf []
        rw [restrict_nil] at hh₀
        exact ⟨h₀, hh₀G, by
          rw [← TruncatedTreeAut.castLE_truncHom hmD h₀, hh₀, TruncatedTreeAut.castLE_truncHom]⟩
      · have hDm : D ≤ m := by omega
        obtain ⟨h₀, hh₀G, hh₀⟩ := hf []
        rw [restrict_nil] at hh₀
        choose k hkG hk using fun x : X ↦
          ih (f.restrictLetter x) (isSelfSimilar_finiteTypeSubgroup P f hf [x])
        have hd_mem : wreathMk 1 (fun x ↦ (h₀.restrictLetter x)⁻¹ * k x) ∈
            branchingProduct (levelStabilizer G (D - 1)) := by
          refine mem_branchingProduct_iff_firstLevelPerm.mpr
            ⟨firstLevelPerm_wreathMk _ _, fun x ↦ ?_⟩
          rw [restrictLetter_wreathMk]
          refine ⟨G.mul_mem (G.inv_mem (hss h₀ hh₀G [x])) (hkG x), ?_⟩
          have hcast_h₀ : TreeAut.truncHom (D - 1) (h₀.restrictLetter x) =
              TreeAut.truncHom (D - 1) (f.restrictLetter x) := by
            have h1 := congrArg (fun p : TruncatedTreeAut X D ↦
              (TruncatedTreeAut.castLE (by omega : (D - 1) + 1 ≤ D) p).restrictLetter x) hh₀
            simpa using h1
          have hcast_k : TreeAut.truncHom (D - 1) (k x) =
              TreeAut.truncHom (D - 1) (f.restrictLetter x) := by
            have h1 := congrArg (TruncatedTreeAut.castLE (by omega : D - 1 ≤ m)) (hk x)
            simpa using h1
          change TreeAut.truncHom (D - 1) ((h₀.restrictLetter x)⁻¹ * k x) = 1
          rw [map_mul, map_inv, hcast_h₀, hcast_k, inv_mul_cancel]
        have hdG : wreathMk 1 (fun x ↦ (h₀.restrictLetter x)⁻¹ * k x) ∈ G :=
          levelStabilizer_le G D (hstab_D ▸ hd_mem)
        refine ⟨h₀ * wreathMk 1 (fun x ↦ (h₀.restrictLetter x)⁻¹ * k x), G.mul_mem hh₀G hdG, ?_⟩
        apply TruncatedTreeAut.ext_succ
        · have h1 := congrArg (fun p : TruncatedTreeAut X D ↦
            (TruncatedTreeAut.castLE hD p).firstLevelPerm) hh₀
          simp only [TruncatedTreeAut.firstLevelPerm_truncHom, firstLevelPerm_mul,
            firstLevelPerm_wreathMk, mul_one] at h1 ⊢
          exact h1
        · intro x
          simp only [TruncatedTreeAut.truncHom_restrictLetter, restrictLetter_mul,
            firstLevelPerm_wreathMk, Equiv.Perm.one_apply, restrictLetter_wreathMk,
            ← mul_assoc, mul_inv_cancel, one_mul, hk x]
  exact happrox n g hg

end FiniteTypeSubgroups

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness for geometric products: on `Fin 2`, `nonSelfSimilarElem` belongs to
`geometricProduct (Subgroup.zpowers Fin2.odometer) 1`. -/
theorem nonSelfSimilarElem_mem_geometricProduct_zpowers :
    nonSelfSimilarElem ∈ geometricProduct (Subgroup.zpowers Fin2.odometer) 1 := by
  rw [geometricProduct_one_eq_branchingProduct, mem_branchingProduct_iff_firstLevelPerm]
  refine ⟨firstLevelPerm_nonSelfSimilarElem, fun x ↦ ?_⟩
  fin_cases x <;> dsimp
  · rw [restrictLetter_nonSelfSimilarElem_zero]
    exact Subgroup.mem_zpowers _
  · rw [restrictLetter_nonSelfSimilarElem_one]
    exact Subgroup.one_mem _

/-- Negative witness for geometric products: on `Fin 2`, `Fin2.odometer` does not belong to
`geometricProduct ⊤ 1`. -/
theorem Fin2.odometer_notMem_geometricProduct_one :
    Fin2.odometer ∉ geometricProduct (⊤ : Subgroup (TreeAut (Fin 2))) 1 := by
  rw [geometricProduct_one_eq_branchingProduct, mem_branchingProduct_iff_firstLevelPerm]
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h.1
  simp at h0

/-- Negative witness for finite-type subgroups: on `Fin 2`,
`finiteTypeSubgroup (⊥ : Subgroup (TruncatedTreeAut (Fin 2) 1))` is not a regular branch
group. -/
theorem not_isRegularBranch_finiteTypeSubgroup_bot_fin2 :
    ¬ IsRegularBranch (finiteTypeSubgroup (⊥ : Subgroup (TruncatedTreeAut (Fin 2) 1))) := by
  rw [finiteTypeSubgroup_one_eq_iteratedWreathSubgroup, Subgroup.map_bot]
  exact Fin2.not_isRegularBranch_iteratedWreathSubgroup_bot

private theorem Fin2.odometer_mem_finiteTypeSubgroup_zpowers :
    Fin2.odometer ∈
      finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)) := fun v ↦ by
  induction v with
  | nil => simp
  | cons x w ih =>
    rw [restrict_cons]
    fin_cases x
    · simp
    · simpa using ih

/-- Positive depth-2 witness: on `Fin 2`, the finite-type subgroup generated by the depth-2
truncation of `Fin2.odometer` is level-transitive. -/
theorem Fin2.isLevelTransitive_finiteTypeSubgroup_zpowers :
    IsLevelTransitive
      (finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer))) := by
  have hle : Subgroup.zpowers Fin2.odometer ≤
      finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)) :=
    Subgroup.zpowers_le.mpr Fin2.odometer_mem_finiteTypeSubgroup_zpowers
  exact fun n ↦ ActsTransitivelyOnLevel.mono hle (Fin2.isSphericallyTransitive_odometer n)

/-- Positive depth-2 regular branch witness: on `Fin 2`, the finite-type subgroup determined by
`Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)` is regular branch over its level-1
stabilizer. -/
theorem Fin2.isRegularBranchOver_finiteTypeSubgroup_zpowers :
    IsRegularBranchOver
      (finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)))
      (levelStabilizer
        (finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer))) 1) :=
  isRegularBranchOver_finiteTypeSubgroup_levelStabilizer (by norm_num) _
    Fin2.isLevelTransitive_finiteTypeSubgroup_zpowers

/-- Separation witness at depth 2: `nonSelfSimilarElem` does not belong to the depth-2
finite-type subgroup generated by `TreeAut.truncHom 2 Fin2.odometer`. -/
theorem Fin2.nonSelfSimilarElem_notMem_finiteTypeSubgroup_zpowers :
    nonSelfSimilarElem ∉
      finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)) := by
  intro hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (by simpa using hmem [])
  set p := TreeAut.truncHom 2 Fin2.odometer
  have hp2_first : (p ^ 2).firstLevelPerm = 1 := by
    rw [sq, TruncatedTreeAut.firstLevelPerm_mul]; ext x; fin_cases x <;> simp [p]
  have hp2_sec : ∀ x : Fin 2, (p ^ 2).restrictLetter x = TreeAut.truncHom 1 Fin2.odometer := by
    intro x; rw [sq, TruncatedTreeAut.restrictLetter_mul]; fin_cases x <;> simp [p]
  have hp4 : p ^ (4 : ℤ) = 1 := by
    have hsq : TreeAut.truncHom 1 (Fin2.odometer * Fin2.odometer) = 1 :=
      TruncatedTreeAut.ext_succ (by ext y; fin_cases y <;> simp) fun _ ↦ Subsingleton.elim _ _
    rw [show (4 : ℤ) = (2 : ℕ) + (2 : ℕ) from rfl, zpow_add, zpow_natCast]
    exact TruncatedTreeAut.ext_succ
      (by rw [TruncatedTreeAut.firstLevelPerm_mul, hp2_first, mul_one]; rfl)
      fun x ↦ by
        rw [TruncatedTreeAut.restrictLetter_mul, hp2_first, Equiv.Perm.one_apply, hp2_sec x,
          ← map_mul, hsq, TruncatedTreeAut.one_restrictLetter]
  have hmod : p ^ k = p ^ (k % 4) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 4, zpow_add, zpow_mul, hp4, one_zpow, one_mul]
  rw [hmod] at hk
  have hk_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk_cases with h | h | h | h
  · rw [h, zpow_zero] at hk
    have h0 := congrArg
      (fun q : TruncatedTreeAut (Fin 2) 2 ↦ (q.restrictLetter 0).firstLevelPerm 0) hk
    simp at h0
  · rw [h, zpow_one] at hk
    have hperm := congrArg (fun q : TruncatedTreeAut (Fin 2) 2 ↦ q.firstLevelPerm 0) hk
    simp [p] at hperm
  · rw [h, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at hk
    have h1 := congrArg
      (fun q : TruncatedTreeAut (Fin 2) 2 ↦ (q.restrictLetter 1).firstLevelPerm 0) hk
    simp [hp2_sec 1] at h1
  · rw [h, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast] at hk
    have hperm := congrArg (fun q : TruncatedTreeAut (Fin 2) 2 ↦ q.firstLevelPerm 0) hk
    simp [p, pow_succ] at hperm

/-- Depth-2 separation from depth-1 iterated wreath subgroups: the depth-2 finite-type subgroup
generated by `TreeAut.truncHom 2 Fin2.odometer` does not equal `iteratedWreathSubgroup (Fin 2) H`
for any `H ≤ Equiv.Perm (Fin 2)`. -/
theorem Fin2.finiteTypeSubgroup_zpowers_ne_iteratedWreathSubgroup
    (H : Subgroup (Equiv.Perm (Fin 2))) :
    finiteTypeSubgroup (Subgroup.zpowers (TreeAut.truncHom 2 Fin2.odometer)) ≠
      iteratedWreathSubgroup (Fin 2) H := by
  intro heq
  have hodo : Fin2.odometer ∈ iteratedWreathSubgroup (Fin 2) H :=
    heq ▸ Fin2.odometer_mem_finiteTypeSubgroup_zpowers
  have hswap : Equiv.swap (0 : Fin 2) 1 ∈ H := by simpa using hodo []
  have htop : H = ⊤ := eq_top_iff.mpr fun σ _ ↦ by
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · convert H.one_mem; ext x; fin_cases x <;> simp [h0, h1]
    · convert hswap; ext x; fin_cases x <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  exact Fin2.nonSelfSimilarElem_notMem_finiteTypeSubgroup_zpowers
    (heq ▸ show nonSelfSimilarElem ∈ iteratedWreathSubgroup (Fin 2) H from
      htop ▸ fun _ ↦ Subgroup.mem_top _)

end Witnesses

end TreeAut
