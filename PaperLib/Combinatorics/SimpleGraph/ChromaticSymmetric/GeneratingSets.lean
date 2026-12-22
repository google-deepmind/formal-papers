module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.ConnectedSpanning
public import PaperLib.Combinatorics.SymmetricFunction.PowerSumGenerators
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Cho--van Willigenburg Chromatic Generating Sets and the Star Formula

Over any commutative $\mathbb{Q}$-algebra $R$, this module combines Stanley's power-sum expansion,
alternating positivity of connected spanning subgraphs, and triangular homogeneous generator freedom
to prove the Cho--van Willigenburg theorem for $\Lambda_R$, together with their explicit
power-sum expansion for star graphs:

1. **Cho--van Willigenburg chromatic basis theorem (`SimpleGraph.chromaticSymmAlgEquiv`,
   `SimpleGraph.algebraicIndependent_chromaticSymm`, `SimpleGraph.adjoin_range_chromaticSymm`)**:
   Any family $\{G_n\}_{n \in \mathbb{N}_+}$ of connected finite simple graphs with $|V(G_n)| = n$
   induces an $R$-algebra isomorphism $R[X_1, X_2, \dots] \xrightarrow{\sim} \Lambda_R$,
   $X_n \mapsto X_{G_n}$.
2. **Star graph formula (`SimpleGraph.starPartition`, `SimpleGraph.chromaticSymm_starGraph`)**:
   For any finite vertex type `V` with `|V| = n + 1` and center `r : V`, proving
   $$X_{S_{n+1}} = \sum_{i = 0}^{n} (-1)^i \binom{n}{i} p_{(i + 1, 1^{n - i})}.$$

## Main declarations

- `SimpleGraph.chromaticSymmAlgEquiv`, `SimpleGraph.chromaticSymmAlgEquiv_apply`,
  `SimpleGraph.algebraicIndependent_chromaticSymm`, `SimpleGraph.adjoin_range_chromaticSymm`
- `SimpleGraph.starPartition`, `SimpleGraph.starPartition_parts`,
  `SimpleGraph.chromaticSymm_starGraph`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open DirectSum Finset MvPolynomial TauCeti

/-! ### Cho--van Willigenburg Chromatic Generating Sets -/

section ChoVanWilligenburg

private lemma of_stableChromaticSymm_congr {V : Type*} [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) {m n : ℕ} (hm : Fintype.card V = m) (hn : m = n) :
    (DirectSum.of (fun k ↦ ↥(stableSymmetricSubmodule R k)) (Fintype.card V)
        (stableChromaticSymm R G) : SymmetricFunction R) =
      DirectSum.of _ n
        (cast (congrArg (fun k ↦ ↥(stableSymmetricSubmodule R k)) (hm.trans hn))
          (stableChromaticSymm R G)) := by
  subst hn
  subst hm
  rfl

/-- **Cho--van Willigenburg theorem (algebra equivalence)**: over any commutative
$\mathbb{Q}$-algebra $R$ (in particular any characteristic-zero field $\mathbbm{k}$), any family
$\{G_n\}_{n \in \mathbb{N}_+}$ of connected finite simple graphs with $|V(G_n)| = n$ yields an
$R$-algebra isomorphism $R[X_1, X_2, \dots] \xrightarrow{\sim} \Lambda_R$ sending
$X_n \mapsto X_{G_n}$. -/
noncomputable def chromaticSymmAlgEquiv {R : Type*} [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  SymPowerSum.triangularGenAlgEquiv (fun n ↦ chromaticSymm R (G n))
    (fun n ↦ by
      rw [chromaticSymm_def, of_stableChromaticSymm_congr R (G n) (hcard n) rfl,
        DirectSum.of_eq_same])
    (fun n ↦ by
      have : Nonempty (V n) := (hconn n).nonempty
      have hrepr : ∀ (m : ℕ) (hm : Fintype.card (V n) = m),
          (stablePsumBasis R m).repr
            (DirectSum.of (fun k ↦ ↥(stableSymmetricSubmodule R k)) (Fintype.card (V n))
              (stableChromaticSymm R (G n)) m)
            (Nat.Partition.indiscrete m) = (connectedSpanningSignedCount (G n) : R) := by
        rintro m rfl
        rw [DirectSum.of_eq_same]
        exact stablePsumBasis_repr_stableChromaticSymm_indiscrete R (G n)
      rw [chromaticSymm_def, hrepr (n : ℕ) (hcard n)]
      have hne : (connectedSpanningSignedCount (G n) : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (connectedSpanningSignedCount_ne_zero (G n) (hconn n))
      simpa using (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℚ R))

@[simp, grind =] theorem chromaticSymmAlgEquiv_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ))
    (p : MvPolynomial ℕ+ R) :
    chromaticSymmAlgEquiv (R := R) G hconn hcard p =
      MvPolynomial.aeval (fun n ↦ chromaticSymm R (G n)) p := by
  rw [chromaticSymmAlgEquiv, SymPowerSum.triangularGenAlgEquiv_apply]

/-- **Cho--van Willigenburg algebraic independence**: over any commutative $\mathbb{Q}$-algebra
$R$, $\{X_{G_n}\}_{n \in \mathbb{N}_+}$ are algebraically independent over $R$. -/
theorem algebraicIndependent_chromaticSymm {R : Type*} [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    AlgebraicIndependent R (fun n : ℕ+ ↦ chromaticSymm R (G n)) := by
  have heq : (MvPolynomial.aeval (fun n ↦ chromaticSymm R (G n)) :
        MvPolynomial ℕ+ R →ₐ[R] SymmetricFunction R) =
      (chromaticSymmAlgEquiv (R := R) G hconn hcard).toAlgHom :=
    AlgHom.ext fun p ↦ (chromaticSymmAlgEquiv_apply G hconn hcard p).symm
  rw [AlgebraicIndependent, heq]
  exact (chromaticSymmAlgEquiv (R := R) G hconn hcard).injective

/-- **Cho--van Willigenburg generation**: over any commutative $\mathbb{Q}$-algebra $R$,
$\Lambda_R = R[X_{G_1}, X_{G_2}, \dots]$. -/
theorem adjoin_range_chromaticSymm {R : Type*} [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    Algebra.adjoin R (Set.range fun n : ℕ+ ↦ chromaticSymm R (G n)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := (chromaticSymmAlgEquiv (R := R) G hconn hcard).surjective y
  exact ⟨p, (chromaticSymmAlgEquiv_apply G hconn hcard p).symm⟩

end ChoVanWilligenburg

/-! ### Explicit Chromatic Symmetric Power-Sum Expansion of Star Graphs -/

section StarExample

/-- The hook partition $(i + 1, 1^{n - i}) \vdash (n + 1)$ for $i \le n$. -/
def starPartition (n i : ℕ) (hi : i ≤ n) : (n + 1).Partition where
  parts := (i + 1) ::ₘ Multiset.replicate (n - i) 1
  parts_pos {k} hk := by
    rcases Multiset.mem_cons.mp hk with rfl | hk'
    · exact Nat.succ_pos i
    · rw [Multiset.eq_of_mem_replicate hk']; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

@[simp, grind =] theorem starPartition_parts (n i : ℕ) (hi : i ≤ n) :
    (starPartition n i hi).parts = (i + 1) ::ₘ Multiset.replicate (n - i) 1 := (rfl)

/-- **Cho--van Willigenburg star formula**: for any finite vertex type `V` with `|V| = n + 1` and
center `r : V`,
$$X_{S_{n+1}} = \sum_{i = 0}^{n} (-1)^i \binom{n}{i} p_{(i + 1, 1^{n - i})}.$$ -/
theorem chromaticSymm_starGraph {V : Type*} [Fintype V] (R : Type*) [CommRing R]
    {n : ℕ} (hV : Fintype.card V = n + 1) (r : V) :
    chromaticSymm R (starGraph r) =
      ∑ i : Fin (n + 1),
        ((-1 : R) ^ (i : ℕ) * (Nat.choose n (i : ℕ) : R)) •
          DirectSum.of _ (n + 1)
            (stablePsumPart R (starPartition n (i : ℕ) (Nat.lt_succ_iff.mp i.isLt))) := by
  classical
  rw [chromaticSymm_eq_sum_psumPart]
  let U : Finset V := Finset.univ.erase r
  have hU_card : U.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hV, Nat.add_sub_cancel]
  have hedge_bij : ∀ T ∈ U.powerset,
      T.image (fun x ↦ s(r, x)) ∈ (starGraph r).edgeFinset.powerset := fun T hT ↦ by
    rw [Finset.mem_powerset] at hT ⊢
    intro e he
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp he
    have hxr : x ≠ r := (Finset.mem_erase.mp (hT hxT)).1
    exact (starGraph r).mem_edgeFinset.mpr (starGraph_adj.mpr ⟨hxr.symm, Or.inl rfl⟩)
  have hedge_inj : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset,
      T₁.image (fun x ↦ s(r, x)) = T₂.image (fun x ↦ s(r, x)) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_powerset] at hT₁ hT₂
    ext x
    constructor
    · intro hx₁
      have hmem : s(r, x) ∈ T₂.image (fun y ↦ s(r, y)) :=
        hEq ▸ Finset.mem_image_of_mem _ hx₁
      obtain ⟨y, hy₂, hsym⟩ := Finset.mem_image.mp hmem
      have hyr : y ≠ r := (Finset.mem_erase.mp (hT₂ hy₂)).1
      rcases Sym2.eq_iff.mp hsym with ⟨_, hyx⟩ | ⟨_, hyr'⟩
      · exact hyx ▸ hy₂
      · exact absurd hyr' hyr
    · intro hx₂
      have hmem : s(r, x) ∈ T₁.image (fun y ↦ s(r, y)) :=
        hEq.symm ▸ Finset.mem_image_of_mem _ hx₂
      obtain ⟨y, hy₁, hsym⟩ := Finset.mem_image.mp hmem
      have hyr : y ≠ r := (Finset.mem_erase.mp (hT₁ hy₁)).1
      rcases Sym2.eq_iff.mp hsym with ⟨_, hyx⟩ | ⟨_, hyr'⟩
      · exact hyx ▸ hy₁
      · exact absurd hyr' hyr
  have hcard_img : ∀ T ∈ U.powerset, (T.image fun x ↦ s(r, x)).card = T.card := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have hxr : x ≠ r := (Finset.mem_erase.mp (hT hx)).1
    rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl hxr
  have hcomp_star : ∀ T ∈ U.powerset,
      (componentPartition
          (SimpleGraph.fromEdgeSet
            (((T.image fun x ↦ s(r, x)) : Finset (Sym2 V)) : Set (Sym2 V)))).parts =
        (T.card + 1) ::ₘ Multiset.replicate (n - T.card) 1 := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hr_not_T : r ∉ T := fun hrT ↦ (Finset.mem_erase.mp (hTU hrT)).1 rfl
    let H : SimpleGraph V :=
      SimpleGraph.fromEdgeSet (((T.image fun x ↦ s(r, x)) : Finset (Sym2 V)) : Set (Sym2 V))
    have hH_adj : ∀ u v : V, H.Adj u v ↔ (u = r ∧ v ∈ T) ∨ (v = r ∧ u ∈ T) := by
      intro u v
      simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxT, hsym⟩, huv⟩
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hxT⟩
        · exact Or.inr ⟨rfl, hxT⟩
      · rintro (⟨rfl, hvT⟩ | ⟨rfl, huT⟩)
        · exact ⟨⟨v, hvT, rfl⟩, fun hrv ↦ hr_not_T (hrv ▸ hvT)⟩
        · exact ⟨⟨u, huT, Sym2.eq_swap⟩, fun hur ↦ hr_not_T (hur ▸ huT)⟩
    have hH_reach : ∀ u v : V, H.Reachable u v ↔
        u = v ∨ (u ∈ insert r T ∧ v ∈ insert r T) := by
      intro u v
      constructor
      · rintro ⟨w⟩
        induction w with
        | nil => exact Or.inl rfl
        | @cons a b c hab _ ih =>
          have hab_mem : a ∈ insert r T ∧ b ∈ insert r T := by
            rcases (hH_adj a b).mp hab with ⟨rfl, hbT⟩ | ⟨rfl, haT⟩
            · exact ⟨Finset.mem_insert_self a T, Finset.mem_insert_of_mem hbT⟩
            · exact ⟨Finset.mem_insert_of_mem haT, Finset.mem_insert_self b T⟩
          rcases ih with rfl | ⟨_, hc⟩
          · exact Or.inr hab_mem
          · exact Or.inr ⟨hab_mem.1, hc⟩
      · rintro (rfl | ⟨hu, hv⟩)
        · exact Reachable.refl u
        · have hr_u : H.Reachable r u := by
            rcases Finset.mem_insert.mp hu with rfl | huT
            · exact Reachable.refl u
            · exact Adj.reachable ((hH_adj r u).mpr (Or.inl ⟨rfl, huT⟩))
          have hr_v : H.Reachable r v := by
            rcases Finset.mem_insert.mp hv with rfl | hvT
            · exact Reachable.refl v
            · exact Adj.reachable ((hH_adj r v).mpr (Or.inl ⟨rfl, hvT⟩))
          exact hr_u.symm.trans hr_v
    let W : Finset V := U \ T
    have hTW_sub : T ⊆ U := hTU
    have hW_card : W.card = n - T.card := by
      rw [Finset.card_sdiff_of_subset hTW_sub, hU_card]
    have hsupp_r : (H.connectedComponentMk r).supp.ncard = T.card + 1 := by
      have hset : (H.connectedComponentMk r).supp = ((insert r T : Finset V) : Set V) := by
        ext v
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe]
        rw [hH_reach]
        constructor
        · rintro (rfl | ⟨hv, _⟩)
          · exact Finset.mem_insert_self v T
          · exact hv
        · intro hv
          exact Or.inr ⟨hv, Finset.mem_insert_self r T⟩
      rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem hr_not_T]
    have hsupp_w : ∀ w ∈ W, (H.connectedComponentMk w).supp.ncard = 1 := by
      intro w hw
      have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.sdiff_subset hw)).1
      have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
      have hw_not_ins : w ∉ insert r T := by simp [hwr, hwT]
      have hset : (H.connectedComponentMk w).supp = {w} := by
        ext v
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
        rw [hH_reach]
        exact ⟨fun h ↦ h.elim id fun ⟨_, hw'⟩ ↦ absurd hw' hw_not_ins, fun h ↦ Or.inl h⟩
      rw [hset, Set.ncard_singleton]
    have hdisj_comp : H.connectedComponentMk r ∉ W.image H.connectedComponentMk := by
      simp only [Finset.mem_image]
      rintro ⟨w, hwW, heq⟩
      have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.sdiff_subset hwW)).1
      have hwT : w ∉ T := (Finset.mem_sdiff.mp hwW).2
      have hreach : H.Reachable w r := ConnectedComponent.exact heq
      rcases (hH_reach w r).mp hreach with rfl | ⟨hw_ins, _⟩
      · exact hwr rfl
      · rcases Finset.mem_insert.mp hw_ins with rfl | hwT'
        · exact hwr rfl
        · exact hwT hwT'
    have hinj_W : Set.InjOn H.connectedComponentMk (W : Set V) := by
      intro x hx y hy hxy
      have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.sdiff_subset hx)).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      rcases (hH_reach x y).mp (ConnectedComponent.exact hxy) with rfl | ⟨hx_ins, _⟩
      · rfl
      · exfalso
        rcases Finset.mem_insert.mp hx_ins with rfl | hxT'
        · exact hxr rfl
        · exact hxT hxT'
    have huniv_comp : (Finset.univ : Finset H.ConnectedComponent) =
        insert (H.connectedComponentMk r) (W.image H.connectedComponentMk) := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
      induction c using ConnectedComponent.ind with
      | h v =>
        by_cases hvr : v = r
        · exact Or.inl (congrArg H.connectedComponentMk hvr)
        · by_cases hvT : v ∈ T
          · left
            exact ConnectedComponent.sound
              ((hH_reach v r).mpr (Or.inr ⟨Finset.mem_insert_of_mem hvT,
                Finset.mem_insert_self r T⟩))
          · right
            exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩, hvT⟩,
              rfl⟩
    rw [componentPartition_parts, huniv_comp, Finset.insert_val_of_notMem hdisj_comp,
      Multiset.map_cons, hsupp_r, Finset.image_val_of_injOn hinj_W, Multiset.map_map]
    congr 1
    have hconst : Multiset.map ((fun c : H.ConnectedComponent ↦ c.supp.ncard) ∘
        H.connectedComponentMk) W.val = Multiset.map (fun _ ↦ 1) W.val :=
      Multiset.map_congr rfl fun w hw ↦ hsupp_w w hw
    rw [hconst, Multiset.map_const']
    have hcard_eq : W.val.card = n - T.card := by
      change W.card = n - T.card
      exact hW_card
    rw [hcard_eq]
  have hsum_eq : (∑ S ∈ (starGraph r).edgeFinset.powerset, ((-1 : R) ^ S.card) •
        DirectSum.of _ (Fintype.card V)
          (stablePsumPart R
            (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))))) =
      ∑ T ∈ U.powerset,
        if hTn : T.card ≤ n then
          ((-1 : R) ^ T.card) •
            DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n + 1)
              (stablePsumPart R (starPartition n T.card hTn))
        else 0 := by
    refine (Finset.sum_bij (s := U.powerset) (t := (starGraph r).edgeFinset.powerset)
      (fun T _ ↦ T.image fun x ↦ s(r, x))
      hedge_bij
      hedge_inj
      (fun S hS ↦ by
        rw [Finset.mem_powerset] at hS
        let T : Finset V := U.filter fun x ↦ s(r, x) ∈ S
        have hT_mem : T ∈ U.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        refine ⟨T, hT_mem, ?_⟩
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, T]
        constructor
        · rintro ⟨x, ⟨_, hxS⟩, rfl⟩
          exact hxS
        · intro heS
          have heG := (starGraph r).mem_edgeFinset.mp (hS heS)
          induction e using Sym2.ind with
          | _ a b =>
            have hab := starGraph_adj.mp heG
            rcases hab.2 with rfl | rfl
            · exact ⟨b, ⟨Finset.mem_erase.mpr ⟨hab.1.symm, Finset.mem_univ b⟩, heS⟩, rfl⟩
            · exact ⟨a, ⟨Finset.mem_erase.mpr ⟨hab.1, Finset.mem_univ a⟩,
                by simpa [Sym2.eq_swap] using heS⟩, Sym2.eq_swap⟩)
      fun T hT ↦ by
        have hTn : T.card ≤ n :=
          hU_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [dite_eq_left hTn, hcard_img T hT]
        congr 1
        refine SymmetricFunction.ext_specialization fun d ↦ ?_
        rw [SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
          coe_stableSymmetricProj_stablePsumPart,
          coe_stableSymmetricProj_stablePsumPart,
          MvPolynomial.psumPart, MvPolynomial.psumPart, hcomp_star T hT, starPartition_parts]).symm
  have hbi : U.powerset = (Finset.range (n + 1)).biUnion fun k ↦ U.powersetCard k := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hTU
      exact ⟨T.card, Nat.lt_succ_of_le (hU_card ▸ Finset.card_le_card hTU), hTU, rfl⟩
    · rintro ⟨_, _, hTU, _⟩
      exact hTU
  rw [hsum_eq, hbi, Finset.sum_biUnion]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hconst : ∀ T ∈ U.powersetCard (i : ℕ),
        (if hTn : T.card ≤ n then
          ((-1 : R) ^ T.card) •
            DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n + 1)
              (stablePsumPart R (starPartition n T.card hTn))
        else 0) =
        ((-1 : R) ^ (i : ℕ)) •
          DirectSum.of _ (n + 1) (stablePsumPart R (starPartition n (i : ℕ) hi)) := by
      intro T hT
      have hTc : T.card = (i : ℕ) := (Finset.mem_powersetCard.mp hT).2
      have hTn : T.card ≤ n := hTc ▸ hi
      rw [dite_eq_left hTn]
      have hsub : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n),
          ((-1 : R) ^ a) •
            DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n + 1)
              (stablePsumPart R (starPartition n a ha)) =
          ((-1 : R) ^ b) •
            DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n + 1)
              (stablePsumPart R (starPartition n b hb)) := by
        rintro _ _ rfl _ _
        rfl
      exact hsub hTc hTn hi
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hU_card,
      nsmul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast]
    ring
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun T hTa hTb ↦
      hab ((Finset.mem_powersetCard.mp hTa).2.symm.trans (Finset.mem_powersetCard.mp hTb).2)

end StarExample

end SimpleGraph
