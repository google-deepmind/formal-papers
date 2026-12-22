module

public import PaperLib.SetTheory.AntiFoundation.Graphs

/-!
# Canonical Pictures, Exact Pictures, Graph Extensionality, and Well-Founded Copies

This module develops graph isomorphism formulas, pushforwards along internal bijections,
well-founded copies of arbitrary APGs, canonical set pictures $G_X$, exact pictures,
extensionality, the child-subgraph relation $\approx$, $\cong$-extensionality, and normality
inside any model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`:

1. **Syntactic graph isomorphism formulas**: `BoundedFormula.isGraphIsoFunB`,
   `BoundedFormula.isGraphIsoB`, `UniformFODef.isGraphIsoFun`, `UniformFODef.isGraphIso`.
2. **Pushforward graphs and well-founded copies**: `mapGraph`, `isGraphIsoFun_mapGraph`,
   `isAPG_mapGraph`, `isGraphIso_mapGraph`, and `exists_wf_iso_apg`.
3. **Canonical pictures and exact pictures**: `canonicalPic` ($G_X$), `graphChildren_canonicalPic`,
   `isAPG_canonicalPic`, `descSubgraph_canonicalPic`, `isGraphExt_canonicalPic`, `IsExactPicOf`,
   `IsExactPic`, `isExactPic_isGraphExt`.
4. **Extensionality, $\approx$, and normality**: `IsGraphExt`, `approxRel` ($\approx$),
   `approxRel_refl`, `approxRel_symm`, `approxRel_trans`, `isGraphExt_iff_approxExt`,
   `IsGraphIsoExt`, `IsNormalAFA`, `isNormalAFA_iff_canonicalPic_inj`.
5. **Universe-free formulas and `ZFSet` witnesses**: `eqCanonicalPicB`, `isExactPicOfB`,
   `isExactPicB`, `approxRelB`, `isGraphExtB`, `isGraphIsoExtB`, `isNormalAFASentence`, and
   `zfset_graphPictures_witnesses`.

## Main declarations

* `FirstOrder.Language.BoundedFormula.isGraphIsoFunB`, `isGraphIsoB`, `eqCanonicalPicB`,
  `isExactPicOfB`, `isExactPicB`, `approxRelB`, `isGraphExtB`, `isGraphIsoExtB`.
* `FirstOrder.Language.mapGraph`, `exists_wf_iso_apg`.
* `FirstOrder.Language.canonicalPic`, `isAPG_canonicalPic`, `descSubgraph_canonicalPic`,
  `IsExactPicOf`, `IsExactPic`, `isExactPic_isGraphExt`.
* `FirstOrder.Language.IsGraphExt`, `approxRel`, `isGraphExt_iff_approxExt`, `IsGraphIsoExt`,
  `IsNormalAFA`, `isNormalAFA_iff_canonicalPic_inj`, `isNormalAFASentence`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Syntactic graph isomorphism formulas -/

namespace BoundedFormula

/-- Universe-free formula asserting `IsGraphIsoFun hV (xs 0) (xs 1) (xs 2)`. -/
def isGraphIsoFunB3 : Language.set.BoundedFormula Empty 3 :=
  let f9 : Fin 9 := (0 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let vg9 : Fin 9 := (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc
  let vg'9 : Fin 9 := (Fin.last 4).castSucc.castSucc.castSucc.castSucc
  let eg9 : Fin 9 := (Fin.last 5).castSucc.castSucc.castSucc
  let eg'9 : Fin 9 := (Fin.last 6).castSucc.castSucc
  let pg9 : Fin 9 := (Fin.last 7).castSucc
  let pg'9 : Fin 9 := Fin.last 8
  let edgeCond : Language.set.BoundedFormula Empty 9 :=
    bdAllB vg9 (bdAllB vg9.castSucc (bdAllB vg'9.castSucc.castSucc
      (bdAllB vg'9.castSucc.castSucc.castSucc
        (isAppliedB f9.castSucc.castSucc.castSucc.castSucc (Fin.last 9).castSucc.castSucc.castSucc
            (Fin.last 11).castSucc ⟹
          isAppliedB f9.castSucc.castSucc.castSucc.castSucc (Fin.last 10).castSucc.castSucc
            (Fin.last 12) ⟹
          ((isAppliedB eg9.castSucc.castSucc.castSucc.castSucc
              (Fin.last 9).castSucc.castSucc.castSucc (Fin.last 10).castSucc.castSucc).iff
            (isAppliedB eg'9.castSucc.castSucc.castSucc.castSucc
              (Fin.last 11).castSucc (Fin.last 12)))))))
  let ptCond : Language.set.BoundedFormula Empty 9 :=
    isAppliedB f9 pg9 pg'9 ⊔ ((bmem pg9 vg9).not ⊓ isEmptyB pg'9)
  let body : Language.set.BoundedFormula Empty 9 :=
    isBijIntoB f9 vg9 vg'9 ⊓ ptCond ⊓ edgeCond
  letExistsB (eqGraphVertB (Fin.last 3) (1 : Fin 3).castSucc)
    (letExistsB (eqGraphVertB (Fin.last 4) (2 : Fin 3).castSucc.castSucc)
      (letExistsB (eqGraphEdgeB (Fin.last 5) (1 : Fin 3).castSucc.castSucc.castSucc)
        (letExistsB (eqGraphEdgeB (Fin.last 6) (2 : Fin 3).castSucc.castSucc.castSucc.castSucc)
          (letExistsB (eqGraphPointB (Fin.last 7)
              (1 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc)
            (letExistsB (eqGraphPointB (Fin.last 8)
                (2 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) body)))))

/-- Universe-free formula asserting `IsGraphIsoFun hV f g g'` in context `Fin n`. -/
def isGraphIsoFunB {n : ℕ} (f g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  plug3 isGraphIsoFunB3 f g g'

@[simp]
theorem realize_isGraphIsoFunB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isGraphIsoFunB f g g').Realize v xs ↔ IsGraphIsoFun hV (xs f) (xs g) (xs g') := by
  simp only [isGraphIsoFunB, realize_plug3, isGraphIsoFunB3, realize_letExistsB,
    realize_eqGraphVertB hV, realize_eqGraphEdgeB hV, realize_eqGraphPointB hV, realize_inf,
    realize_isBijIntoB hV, realize_sup, realize_isAppliedB, realize_not, realize_bmem,
    realize_isEmptyB, realize_bdAllB, realize_imp, realize_iff, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, isGraphIsoFun_iff]
  dsimp only [Matrix.vecHead, Matrix.vecTail]
  constructor
  · rintro ⟨vg, rfl, vg', rfl, eg, rfl, eg', rfl, pg, rfl, pg', rfl, ⟨⟨hbij, hpt⟩, hedge⟩⟩
    refine ⟨hbij, ?_, fun a b ha hb ↦ ?_⟩
    · rcases hpt with ⟨_, hp, hpeq⟩ | ⟨hnot, hem⟩
      · exact fnApp_eq_of_mem hV (isMapInto_isFn hV hbij.isMapInto) (hpeq ▸ hp)
      · have hno : ¬ ∃ y : V, kuratowskiPair hV (graphPoint hV (xs g)) y ∈ₛ xs f := by
          rintro ⟨y, hy⟩
          obtain ⟨u, _, hu, -, heq⟩ := ((isMapInto_iff hV).mp hbij.isMapInto).1 _ hy
          exact hnot (((kuratowskiPair_inj hV).mp heq).1 ▸ hu)
        rw [fnApp_eq_empty_of_not_exists hV hno]
        exact ext_of_model hV fun z ↦
          ⟨fun hz ↦ (not_setMem_emptySet hV z hz).elim, fun hz ↦ (hem z hz).elim⟩
    · have hfa := fnApp_mem_of_isMapInto hV hbij.isMapInto ha
      have hfb := fnApp_mem_of_isMapInto hV hbij.isMapInto hb
      have hiff := hedge a ha b hb (fnApp hV (xs f) a) hfa.2 (fnApp hV (xs f) b) hfb.2
        ⟨_, hfa.1, rfl⟩ ⟨_, hfb.1, rfl⟩
      exact ⟨fun hed ↦ (hiff.mp ⟨_, hed, rfl⟩).choose_spec.2 ▸
          (hiff.mp ⟨_, hed, rfl⟩).choose_spec.1,
        fun hed' ↦ (hiff.mpr ⟨_, hed', rfl⟩).choose_spec.2 ▸
          (hiff.mpr ⟨_, hed', rfl⟩).choose_spec.1⟩
  · rintro ⟨hbij, hpt, hedge⟩
    refine ⟨graphVert hV (xs g), rfl, graphVert hV (xs g'), rfl, graphEdge hV (xs g), rfl,
      graphEdge hV (xs g'), rfl, graphPoint hV (xs g), rfl, graphPoint hV (xs g'), rfl,
      ⟨⟨hbij, ?_⟩, fun a ha b hb fa _ fb _ ⟨p1, hp1, hp1_eq⟩ ⟨p2, hp2, hp2_eq⟩ ↦ ?_⟩⟩
    · by_cases hp : graphPoint hV (xs g) ∈ₛ graphVert hV (xs g)
      · exact Or.inl ⟨_, hpt ▸ (fnApp_mem_of_isMapInto hV hbij.isMapInto hp).1, rfl⟩
      · have hno : ¬ ∃ y : V, kuratowskiPair hV (graphPoint hV (xs g)) y ∈ₛ xs f := by
          rintro ⟨y, hy⟩
          obtain ⟨u, _, hu, -, heq⟩ := ((isMapInto_iff hV).mp hbij.isMapInto).1 _ hy
          exact hp (((kuratowskiPair_inj hV).mp heq).1 ▸ hu)
        have hfn0 : fnApp hV (xs f) (graphPoint hV (xs g)) = emptySet hV :=
          fnApp_eq_empty_of_not_exists hV hno
        have hpt' : emptySet hV = graphPoint hV (xs g') := hfn0.symm.trans hpt
        exact Or.inr ⟨hp, fun z hz ↦ not_setMem_emptySet hV z (hpt'.symm ▸ hz)⟩
    · have hfa_eq : fa = fnApp hV (xs f) a :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hbij.isMapInto) (hp1_eq ▸ hp1)).symm
      have hfb_eq : fb = fnApp hV (xs f) b :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hbij.isMapInto) (hp2_eq ▸ hp2)).symm
      rw [hfa_eq, hfb_eq]
      exact ⟨fun ⟨_, hed, heq⟩ ↦ ⟨_, (hedge a b ha hb).mp (heq ▸ hed), rfl⟩,
        fun ⟨_, hed', heq'⟩ ↦ ⟨_, (hedge a b ha hb).mpr (heq' ▸ hed'), rfl⟩⟩

/-- Universe-free formula asserting `IsGraphIso hV g g'` in context `Fin n`. -/
def isGraphIsoB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  isAPGB g ⊓ isAPGB g' ⊓ (isGraphIsoFunB (Fin.last n) g.castSucc g'.castSucc).ex

@[simp]
theorem realize_isGraphIsoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isGraphIsoB g g').Realize v xs ↔ IsGraphIso hV (xs g) (xs g') := by
  simp only [isGraphIsoB, realize_inf, realize_isAPGB hV, realize_ex, realize_isGraphIsoFunB hV,
    Fin.snoc_last, Fin.snoc_castSucc, isGraphIso_iff, and_assoc]

end BoundedFormula

theorem UniformFODef.isGraphIsoFun {n : ℕ} (f g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsGraphIsoFun hV (xs f) (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.isGraphIsoFunB f g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isGraphIsoFunB hV f g g' _ _

theorem UniformFODef.isGraphIso {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsGraphIso hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.isGraphIsoB g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isGraphIsoB hV g g' _ _

theorem UniformFODef.eq_graphVert {n : ℕ} (v g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs v = graphVert hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqGraphVertB v g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqGraphVertB hV v g _ _

theorem UniformFODef.eq_graphEdge {n : ℕ} (e g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs e = graphEdge hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqGraphEdgeB e g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqGraphEdgeB hV e g _ _

theorem UniformFODef.eq_graphPoint {n : ℕ} (p g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = graphPoint hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqGraphPointB p g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqGraphPointB hV p g _ _

/-! ### 2. Pushforward graphs and well-founded copies -/

theorem UniformFODef.mapGraphEdge :
    UniformFODef (fun V _ hV (xs : Fin 3 → V) ↦
      ∃ u w u' w' : V, u ∈ₛ graphVert hV (xs 0) ∧ w ∈ₛ graphVert hV (xs 0) ∧
        kuratowskiPair hV u w ∈ₛ graphEdge hV (xs 0) ∧
        xs 2 = kuratowskiPair hV u' w' ∧
        kuratowskiPair hV u u' ∈ₛ xs 1 ∧ kuratowskiPair hV w w' ∈ₛ xs 1) := by
  have h1 := UniformFODef.letUnique₁ (fun V _ hV (ys : Fin 7 → V) ↦ graphVert hV (ys 0))
    (UniformFODef.eq_graphVert (Fin.last 7) 0)
    (UniformFODef.letUnique₁ (fun V _ hV (zs : Fin 8 → V) ↦ graphEdge hV (zs 0))
      (UniformFODef.eq_graphEdge (Fin.last 8) 0)
      ((UniformFODef.of_mem 3 7).and ((UniformFODef.of_mem 4 7).and
        ((UniformFODef.mem_kuratowskiPair 8 3 4).and
          ((UniformFODef.eq_kuratowskiPair 2 5 6).and
            ((UniformFODef.mem_kuratowskiPair 1 3 5).and
              (UniformFODef.mem_kuratowskiPair 1 4 6)))))))
  have h2 := UniformFODef.ex (UniformFODef.ex (UniformFODef.ex (UniformFODef.ex h1)))
  exact h2.congr fun _ _ _ _ ↦ Iff.rfl

section MapGraphAndWF

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Pushforward graph `(b, {(f(u), f(w)) | u, w ∈ V_g, (u, w) ∈ E_g}, f(p_g))` along an
internal map `f : V_g → b`. -/
noncomputable def mapGraph (g f b : V) : V :=
  let edge := FODefOn.sepSet hV (UniformFODef.mapGraphEdge.foDefOn V hV) ![g, f] (cartProd hV b b)
  mkGraph hV b edge (fnApp hV f (graphPoint hV g))

@[simp]
theorem graphVert_mapGraph (g f b : V) : graphVert hV (mapGraph hV g f b) = b := by
  dsimp only [mapGraph]; exact graphVert_mkGraph hV _ _ _

@[simp]
theorem graphPoint_mapGraph (g f b : V) :
    graphPoint hV (mapGraph hV g f b) = fnApp hV f (graphPoint hV g) := by
  dsimp only [mapGraph]; exact graphPoint_mkGraph hV _ _ _

theorem setMem_graphEdge_mapGraph_iff {g f b p : V} (hf : IsBijInto hV f (graphVert hV g) b) :
    p ∈ₛ graphEdge hV (mapGraph hV g f b) ↔
      ∃ u w : V, u ∈ₛ graphVert hV g ∧ w ∈ₛ graphVert hV g ∧
        kuratowskiPair hV u w ∈ₛ graphEdge hV g ∧
        p = kuratowskiPair hV (fnApp hV f u) (fnApp hV f w) := by
  dsimp only [mapGraph]
  rw [graphEdge_mkGraph, FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  constructor
  · rintro ⟨_, u, w, u', w', hu, hw, hed, rfl, hfu, hfw⟩
    have hu_eq : u' = fnApp hV f u :=
      (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.isMapInto) hfu).symm
    have hw_eq : w' = fnApp hV f w :=
      (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.isMapInto) hfw).symm
    exact ⟨u, w, hu, hw, hed, by rw [hu_eq, hw_eq]⟩
  · rintro ⟨u, w, hu, hw, hed, rfl⟩
    have hfu := fnApp_mem_of_isMapInto hV hf.isMapInto hu
    have hfw := fnApp_mem_of_isMapInto hV hf.isMapInto hw
    exact ⟨⟨fnApp hV f u, fnApp hV f w, hfu.2, hfw.2, rfl⟩,
      u, w, fnApp hV f u, fnApp hV f w, hu, hw, hed, rfl, hfu.1, hfw.1⟩

theorem isGraphIsoFun_mapGraph {g f b : V} (hf : IsBijInto hV f (graphVert hV g) b) :
    IsGraphIsoFun hV f g (mapGraph hV g f b) := by
  refine ⟨by rw [graphVert_mapGraph]; exact hf, (graphPoint_mapGraph hV g f b).symm,
    fun a c ha hc ↦ ?_⟩
  rw [setMem_graphEdge_mapGraph_iff hV hf]
  constructor
  · intro hed; exact ⟨a, c, ha, hc, hed, rfl⟩
  · rintro ⟨u, w, hu, hw, hed, heq⟩
    obtain ⟨hfa, hfc⟩ := (kuratowskiPair_inj hV).mp heq
    have hua : a = u := (isInjOn_iff_fnApp hV hf.isMapInto).mp hf.isInjOn a u ha hu hfa
    have hwc : c = w := (isInjOn_iff_fnApp hV hf.isMapInto).mp hf.isInjOn c w hc hw hfc
    rwa [hua, hwc]

theorem isAPG_mapGraph {g f b : V} (hg : IsAPG hV g) (hf : IsBijInto hV f (graphVert hV g) b) :
    IsAPG hV (mapGraph hV g f b) := by
  have hiso := isGraphIsoFun_mapGraph hV hf
  have hdir : IsDirectedGraph hV (mapGraph hV g f b) := by
    dsimp only [mapGraph]
    refine isDirectedGraph_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦ ?_)
      (fnApp_mem_of_isMapInto hV hf.isMapInto hg.point_mem).2
    have hp' : p ∈ₛ graphEdge hV (mapGraph hV g f b) := by
      dsimp only [mapGraph]; rwa [graphEdge_mkGraph]
    obtain ⟨u, w, hu, hw, -, rfl⟩ := (setMem_graphEdge_mapGraph_iff hV hf).mp hp'
    exact ⟨_, _, (fnApp_mem_of_isMapInto hV hf.isMapInto hu).2,
      (fnApp_mem_of_isMapInto hV hf.isMapInto hw).2, rfl⟩
  refine ⟨hdir, fun y hy ↦ ?_⟩
  rw [graphVert_mapGraph] at hy
  obtain ⟨x, hx, rfl⟩ := (isSurjOnto_iff_fnApp hV hf.isMapInto).mp hf.isSurjOnto y hy
  rw [graphPoint_mapGraph]
  exact (isGraphIsoFun_reachable_iff hV hg.point_mem hiso hg.point_mem hx).mp (hg.reachable hx)

theorem isGraphIso_mapGraph {g f b : V} (hg : IsAPG hV g) (hf : IsBijInto hV f (graphVert hV g) b) :
    IsGraphIso hV g (mapGraph hV g f b) :=
  ⟨hg, isAPG_mapGraph hV hg hf, f, isGraphIsoFun_mapGraph hV hf⟩

/-- Every APG in `V ⊨ zfcMinusTheory` is isomorphic to a well-founded APG in `IsWF hV`. -/
theorem exists_wf_iso_apg {g : V} (hg : IsAPG hV g) :
    ∃ g' : V, IsWF hV g' ∧ IsAPG hV g' ∧ IsGraphIso hV g g' := by
  obtain ⟨α, f, hα, hf⟩ := exists_bij_ordinal hV (graphVert hV g)
  let g' := mapGraph hV g f α
  have hα_wf : IsWF hV α := isWF_of_isOrdinal hV hα
  have hedge_wf : IsWF hV (graphEdge hV g') := by
    refine isWF_of_subset_isWF hV fun p hp ↦ ?_
    obtain ⟨u, w, hu, hw, -, rfl⟩ := (setMem_graphEdge_mapGraph_iff hV hf).mp hp
    exact isWF_kuratowskiPair hV
      (isWF_mem hV hα_wf (fnApp_mem_of_isMapInto hV hf.isMapInto hu).2)
      (isWF_mem hV hα_wf (fnApp_mem_of_isMapInto hV hf.isMapInto hw).2)
  have hpt_wf : IsWF hV (graphPoint hV g') :=
    isWF_mem hV hα_wf (by
      dsimp only [g']; rw [graphPoint_mapGraph]
      exact (fnApp_mem_of_isMapInto hV hf.isMapInto hg.point_mem).2)
  have hg'_wf : IsWF hV g' := by
    have hdir := (isAPG_mapGraph hV hg hf).isDirectedGraph
    dsimp only [g'] at hedge_wf hpt_wf ⊢
    rw [← hdir.mkGraph_eq, graphVert_mapGraph, mkGraph_def]
    exact isWF_kuratowskiPair hV (isWF_kuratowskiPair hV hα_wf hedge_wf) hpt_wf
  exact ⟨g', hg'_wf, isAPG_mapGraph hV hg hf, isGraphIso_mapGraph hV hg hf⟩

end MapGraphAndWF

/-! ### 3. Canonical pictures and exact pictures -/

section CanonicalPictures

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Canonical picture $G_X := (\mathrm{trcl}(\{X\}), \leftarrow_X, X)$ of `x`, where
`(a, b) ∈ E_{G_X}` iff `b ∈ₛ a` on $\mathrm{trcl}(\{X\})$. -/
noncomputable def canonicalPic (x : V) : V :=
  let vert := trcl hV (singletonSet hV x)
  let φEdge : Language.set.BoundedFormula Empty 2 :=
    (isPairB (1 : Fin 4) 2 3 ⊓ bmem 3 2).ex.ex
  let edge := sepFormulaSet hV φEdge ![] (cartProd hV vert vert)
  mkGraph hV vert edge x

@[simp]
theorem graphVert_canonicalPic (x : V) :
    graphVert hV (canonicalPic hV x) = trcl hV (singletonSet hV x) :=
  graphVert_mkGraph hV _ _ _

@[simp]
theorem graphPoint_canonicalPic (x : V) : graphPoint hV (canonicalPic hV x) = x :=
  graphPoint_mkGraph hV _ _ _

@[simp]
theorem kuratowskiPair_mem_graphEdge_canonicalPic_iff {x a b : V} :
    kuratowskiPair hV a b ∈ₛ graphEdge hV (canonicalPic hV x) ↔
      a ∈ₛ trcl hV (singletonSet hV x) ∧ b ∈ₛ trcl hV (singletonSet hV x) ∧ b ∈ₛ a := by
  dsimp only [canonicalPic]
  rw [graphEdge_mkGraph, setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairB_iff_isKuratowskiPair, realize_bmem, isKuratowskiPair_iff_eq hV]
  constructor
  · rintro ⟨⟨a', b', ha', hb', heq⟩, a'', b'', heq', hba⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq'
    exact ⟨ha', hb', hba⟩
  · rintro ⟨ha, hb, hba⟩
    exact ⟨⟨a, b, ha, hb, rfl⟩, a, b, rfl, hba⟩

theorem graphChildren_canonicalPic {x a : V} (ha : a ∈ₛ trcl hV (singletonSet hV x)) :
    graphChildren hV (canonicalPic hV x) a = a := by
  refine ext_of_model hV fun b ↦ ?_
  rw [setMem_graphChildren_iff, graphVert_canonicalPic,
    kuratowskiPair_mem_graphEdge_canonicalPic_iff]
  exact ⟨fun h ↦ h.2.2.2,
    fun hba ↦ ⟨(isTransitiveSet_trcl hV (singletonSet hV x)).mem_trans ha hba, ha,
      (isTransitiveSet_trcl hV (singletonSet hV x)).mem_trans ha hba, hba⟩⟩

theorem isDirectedGraph_canonicalPic (x : V) : IsDirectedGraph hV (canonicalPic hV x) := by
  dsimp only [canonicalPic]
  refine isDirectedGraph_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦ ?_) ?_
  · exact (setMem_cartProd_iff hV).mp ((setMem_sepFormulaSet_iff hV).mp hp).1
  · exact subset_trcl hV (singletonSet hV x) x ((setMem_singletonSet_iff hV).mpr rfl)

/-- Every canonical picture `canonicalPic hV x` is an APG. -/
theorem isAPG_canonicalPic (x : V) : IsAPG hV (canonicalPic hV x) := by
  refine ⟨isDirectedGraph_canonicalPic hV x, fun b hb ↦ ?_⟩
  rw [graphPoint_canonicalPic]
  rw [graphVert_canonicalPic, trcl_singletonSet, setMem_unionSet_iff,
    setMem_singletonSet_iff] at hb
  rcases hb with rfl | hb_tr
  · exact reachableInGraph_self hV (by
      rw [graphVert_canonicalPic]
      exact subset_trcl hV (singletonSet hV b) b ((setMem_singletonSet_iff hV).mpr rfl))
  · have hP : FODefOn V (fun xs : Fin 3 → V ↦
        ∀ z y : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 1 → z ∈ₛ y →
          ReachableInGraph hV (xs 0) (graphPoint hV (xs 0)) z) := by
      have hU := (UniformFODef.all (UniformFODef.all
        ((UniformFODef.mem_kuratowskiPair (1 : Fin 3).castSucc.castSucc
            (2 : Fin 3).castSucc.castSucc (Fin.last 4)).imp
          ((UniformFODef.of_mem (Fin.last 3).castSucc (Fin.last 4)).imp
            (UniformFODef.letUnique₁
              (fun V _ hV (ys : Fin 5 → V) ↦ graphPoint hV (ys (0 : Fin 3).castSucc.castSucc))
              (UniformFODef.eq_graphPoint (Fin.last 5) (0 : Fin 3).castSucc.castSucc.castSucc)
              (UniformFODef.of_formula (BoundedFormula.reachableInGraphB
                (0 : Fin 3).castSucc.castSucc.castSucc (Fin.last 5)
                (Fin.last 3).castSucc.castSucc))))))).congr
        fun V _ hV _ ↦ by
          simp only [BoundedFormula.realize_reachableInGraphB hV, Fin.snoc_last, Fin.snoc_castSucc]
          rfl
      exact hU.foDefOn V hV
    have hInd := omegaSet_induction hV hP ![canonicalPic hV x, trclSeq hV x]
      (fun z y hy hz ↦ by
        have hy_eq : y = x := (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy).symm.trans
          (fnApp_trclSeq_zero hV x)
        rw [hy_eq] at hz
        have hzx : z ∈ₛ trcl hV (singletonSet hV x) :=
          (isTransitiveSet_trcl hV (singletonSet hV x)).mem_trans
            (subset_trcl hV _ x ((setMem_singletonSet_iff hV).mpr rfl)) hz
        have hxx : x ∈ₛ trcl hV (singletonSet hV x) :=
          subset_trcl hV _ x ((setMem_singletonSet_iff hV).mpr rfl)
        change ReachableInGraph hV (canonicalPic hV x) (graphPoint hV (canonicalPic hV x)) z
        rw [graphPoint_canonicalPic]
        exact reachableInGraph_of_edge hV
          (by rw [graphVert_canonicalPic]; exact hxx)
          (by rw [graphVert_canonicalPic]; exact hzx)
          ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨hxx, hzx, hz⟩))
      (fun k hk ih z y hy hz ↦ by
        obtain ⟨w, hw⟩ := (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.1 k hk
        have hy_eq : y = sUnionSet hV w :=
          (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy).symm.trans
            ((fnApp_trclSeq_succ hV x hk).trans
              (congrArg (sUnionSet hV) (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hw)))
        rw [hy_eq, setMem_sUnionSet_iff] at hz
        obtain ⟨u, huw, hzu⟩ := hz
        have hreach_u : ReachableInGraph hV (canonicalPic hV x)
            (graphPoint hV (canonicalPic hV x)) u := ih u w hw huw
        change ReachableInGraph hV (canonicalPic hV x) (graphPoint hV (canonicalPic hV x)) z
        rw [graphPoint_canonicalPic] at hreach_u ⊢
        have hu_mem : u ∈ₛ trcl hV (singletonSet hV x) :=
          (mem_trcl_iff hV).mpr ⟨k, hk,
            (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hw).symm ▸ huw⟩ |> fun hu_tx ↦
            (trcl_singletonSet hV x ▸ (setMem_unionSet_iff hV).mpr (Or.inr hu_tx))
        have hz_mem : z ∈ₛ trcl hV (singletonSet hV x) :=
          (isTransitiveSet_trcl hV (singletonSet hV x)).mem_trans hu_mem hzu
        exact reachableInGraph_step hV hreach_u
          (by rw [graphVert_canonicalPic]; exact hz_mem)
          ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨hu_mem, hz_mem, hzu⟩))
    obtain ⟨n, hn, hbn⟩ := (mem_trcl_iff hV).mp hb_tr
    obtain ⟨y, hy⟩ := (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.1 n hn
    have hres : ReachableInGraph hV (canonicalPic hV x) (graphPoint hV (canonicalPic hV x)) b :=
      hInd n hn b y hy ((fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy).symm ▸ hbn)
    rwa [graphPoint_canonicalPic] at hres

private lemma reachable_canonicalPic_mem_trcl {x a b : V}
    (hab : ReachableInGraph hV (canonicalPic hV x) a b) :
    b ∈ₛ trcl hV (singletonSet hV a) := by
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hab
  have hP : FODefOn V (fun xs : Fin 4 → V ↦
      xs 3 ∈ₛ succSet hV (xs 1) →
        ∃ y : V, kuratowskiPair hV (xs 3) y ∈ₛ xs 2 ∧ y ∈ₛ trcl hV (singletonSet hV (xs 0))) := by
    have h1 := UniformFODef.letUnique₁ (fun V _ hV (ys : Fin 4 → V) ↦ succSet hV (ys 1))
      (UniformFODef.eq_succSet (Fin.last 4) 1)
      (UniformFODef.of_mem (3 : Fin 4).castSucc (Fin.last 4))
    have h2 := UniformFODef.ex ((UniformFODef.mem_kuratowskiPair 2 3 4).and
      (UniformFODef.letUnique₁ (fun V _ hV (ys : Fin 5 → V) ↦ singletonSet hV (ys 0))
        (UniformFODef.eq_singletonSet (Fin.last 5) 0)
        (UniformFODef.letUnique₁ (fun V _ hV (ys : Fin 6 → V) ↦ trcl hV (ys 5))
          (UniformFODef.eq_trcl (Fin.last 6) 5)
          (UniformFODef.of_mem 4 6))))
    exact (h1.imp h2).foDefOn V hV
  have hInd := omegaSet_induction hV hP ![a, n, v]
    (fun _ ↦ ⟨a, hv0 ▸ (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hn)).1,
      subset_trcl hV (singletonSet hV a) a ((setMem_singletonSet_iff hV).mpr rfl)⟩)
    (fun j hj ih hj1 ↦ by
      change succSet hV j ∈ₛ succSet hV n at hj1
      have hj_n : j ∈ₛ n := by
        rcases (setMem_succSet_iff hV).mp hj1 with hsn | heq
        · exact mem_omegaSet_isTransitiveSet hV hn _ hsn _
            ((setMem_succSet_iff hV).mpr (Or.inr rfl))
        · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
      obtain ⟨y, hy, hy_tr⟩ := ih ((setMem_succSet_iff hV).mpr (Or.inl hj_n))
      have hy_eq : y = fnApp hV v j := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy).symm
      have hsj := fnApp_mem_of_isMapInto hV hvMap hj1
      have hmem := ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp (hvEdge j hj_n)).2.2
      rw [← hy_eq] at hmem
      exact ⟨fnApp hV v (succSet hV j), hsj.1,
        (isTransitiveSet_trcl hV (singletonSet hV a)).mem_trans hy_tr hmem⟩)
    n (isTransitiveSet_omegaSet hV (succSet hV n) (succSet_mem_omegaSet hV hn) n
      ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
  obtain ⟨y, hy, hy_tr⟩ := hInd ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  change kuratowskiPair hV n y ∈ₛ v at hy
  change y ∈ₛ trcl hV (singletonSet hV a) at hy_tr
  rwa [← fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy, hvn] at hy_tr

/-- Descendant subgraph of a canonical picture: `G_X[a] = G_a` for every `a ∈ trcl({X})`. -/
theorem descSubgraph_canonicalPic {x a : V} (ha : a ∈ₛ graphVert hV (canonicalPic hV x)) :
    descSubgraph hV (canonicalPic hV x) a = canonicalPic hV a := by
  have ha_v : a ∈ₛ graphVert hV (canonicalPic hV x) := ha
  rw [graphVert_canonicalPic] at ha
  have hsub_trcl : ∀ b : V, b ∈ₛ trcl hV (singletonSet hV a) → b ∈ₛ trcl hV (singletonSet hV x) :=
    trcl_min_of_isTransitiveSet hV (isTransitiveSet_trcl hV (singletonSet hV x))
      fun z hz ↦ (setMem_singletonSet_iff hV).mp hz ▸ ha
  have hvert : graphVert hV (descSubgraph hV (canonicalPic hV x) a) =
      graphVert hV (canonicalPic hV a) := by
    refine ext_of_model hV fun b ↦ ?_
    rw [setMem_graphVert_descSubgraph_iff, graphVert_canonicalPic, graphVert_canonicalPic]
    constructor
    · rintro ⟨-, hreach⟩; exact reachable_canonicalPic_mem_trcl hV hreach
    · intro hb
      refine ⟨hsub_trcl b hb, ?_⟩
      obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ :=
        (isAPG_canonicalPic hV a).reachable (by rw [graphVert_canonicalPic]; exact hb)
      rw [graphPoint_canonicalPic] at hv0
      refine ⟨n, v, hn, (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, ((isMapInto_iff hV).mp hvMap).2⟩,
          hv0, hvn, fun k hk ↦ ?_⟩
      · obtain ⟨k, y, hk, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hp
        rw [graphVert_canonicalPic] at hy ⊢
        exact ⟨k, y, hk, hsub_trcl y hy, rfl⟩
      · have hmk := (kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp (hvEdge k hk)
        exact (kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr
          ⟨hsub_trcl _ hmk.1, hsub_trcl _ hmk.2.1, hmk.2.2⟩
  have hedge : graphEdge hV (descSubgraph hV (canonicalPic hV x) a) =
      graphEdge hV (canonicalPic hV a) := by
    refine ext_of_model hV fun p ↦ ?_
    constructor
    · intro hp
      obtain ⟨u, w, hu, hw, rfl⟩ := ((isRelOn_iff hV).mp
        (isDirectedGraph_descSubgraph hV (isDirectedGraph_canonicalPic hV x) ha_v).edge_isRelOn)
        p hp
      have h1 := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hp).1
      have hed := ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp h1).2.2
      rw [hvert, graphVert_canonicalPic] at hu hw
      exact (kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨hu, hw, hed⟩
    · intro hp
      obtain ⟨u, w, hu, hw, rfl⟩ :=
        ((isRelOn_iff hV).mp (isDirectedGraph_canonicalPic hV a).edge_isRelOn) p hp
      have hed := ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp hp).2.2
      rw [← hvert] at hu hw
      have hu' := ((setMem_graphVert_descSubgraph_iff hV).mp hu).1
      have hw' := ((setMem_graphVert_descSubgraph_iff hV).mp hw).1
      rw [graphVert_canonicalPic] at hu' hw'
      exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
        ⟨(kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨hu', hw', hed⟩, hu, hw⟩
  have hg1 := isDirectedGraph_descSubgraph hV (isDirectedGraph_canonicalPic hV x) ha_v
  have hg2 := isDirectedGraph_canonicalPic hV a
  rw [← hg1.mkGraph_eq, ← hg2.mkGraph_eq, hvert, hedge,
    graphPoint_descSubgraph, graphPoint_canonicalPic]

end CanonicalPictures

/-! ### 4. Exact pictures, extensionality, $\approx$, and normality -/

section ExtensionalAndNormal

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `g` is an exact picture of `x` if `g` is isomorphic to `canonicalPic hV x`. -/
def IsExactPicOf (g x : V) : Prop :=
  IsGraphIso hV g (canonicalPic hV x)

theorem isExactPicOf_iff {g x : V} : IsExactPicOf hV g x ↔ IsGraphIso hV g (canonicalPic hV x) :=
  Iff.rfl

/-- `g` is an exact picture if it is an exact picture of some set `x` in `V`. -/
def IsExactPic (g : V) : Prop :=
  ∃ x : V, IsExactPicOf hV g x

theorem isExactPic_iff {g : V} : IsExactPic hV g ↔ ∃ x : V, IsGraphIso hV g (canonicalPic hV x) :=
  Iff.rfl

theorem isExactPic_canonicalPic (x : V) : IsExactPic hV (canonicalPic hV x) :=
  ⟨x, isGraphIso_refl hV (isAPG_canonicalPic hV x)⟩

theorem IsExactPic.isAPG {hV : V ⊨ zfcMinusTheory} {g : V} (h : IsExactPic hV g) : IsAPG hV g :=
  let ⟨_, hx⟩ := h; hx.isAPG_left

/-- An APG `g` is *extensional* if distinct vertices have distinct child sets `C_g(a)`. -/
def IsGraphExt (g : V) : Prop :=
  IsAPG hV g ∧
    ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
      graphChildren hV g a₁ = graphChildren hV g a₂ → a₁ = a₂

theorem isGraphExt_iff {g : V} :
    IsGraphExt hV g ↔
      IsAPG hV g ∧ ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
        graphChildren hV g a₁ = graphChildren hV g a₂ → a₁ = a₂ :=
  Iff.rfl

theorem isGraphExt_canonicalPic (x : V) : IsGraphExt hV (canonicalPic hV x) := by
  refine ⟨isAPG_canonicalPic hV x, fun a₁ a₂ ha₁ ha₂ heq ↦ ?_⟩
  rw [graphVert_canonicalPic] at ha₁ ha₂
  rwa [graphChildren_canonicalPic hV ha₁, graphChildren_canonicalPic hV ha₂] at heq

theorem isGraphIsoFun_graphChildren {f g g' a b' : V} (hf : IsGraphIsoFun hV f g g')
    (ha : a ∈ₛ graphVert hV g) :
    b' ∈ₛ graphChildren hV g' (fnApp hV f a) ↔
      ∃ b : V, b ∈ₛ graphChildren hV g a ∧ fnApp hV f b = b' := by
  rw [setMem_graphChildren_iff]
  constructor
  · rintro ⟨hb', hed'⟩
    obtain ⟨b, hb, rfl⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto b' hb'
    exact ⟨b, (setMem_graphChildren_iff hV).mpr ⟨hb, (hf.2.2 a b ha hb).mpr hed'⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hb_v, hed⟩ := (setMem_graphChildren_iff hV).mp hb
    exact ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto hb_v).2, (hf.2.2 a b ha hb_v).mp hed⟩

theorem isGraphExt_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g')
    (hext : IsGraphExt hV g') : IsGraphExt hV g := by
  obtain ⟨hg, _, f, hf⟩ := hiso
  refine ⟨hg, fun a₁ a₂ ha₁ ha₂ hch ↦ ?_⟩
  have hch' : graphChildren hV g' (fnApp hV f a₁) = graphChildren hV g' (fnApp hV f a₂) := by
    refine ext_of_model hV fun b' ↦ ?_
    rw [isGraphIsoFun_graphChildren hV hf ha₁, isGraphIsoFun_graphChildren hV hf ha₂, hch]
  have heq := hext.2 _ _
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₁).2
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₂).2 hch'
  exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn a₁ a₂ ha₁ ha₂ heq

/-- Every exact picture is extensional (by Extensionality of sets in `V`). -/
theorem isExactPic_isGraphExt {g : V} (hg : IsExactPic hV g) : IsGraphExt hV g :=
  let ⟨x, hx⟩ := hg; isGraphExt_of_isGraphIso hV hx (isGraphExt_canonicalPic hV x)

/-- Relation $G \approx G'$ asserting `{G[a] | a ∈ C_G(p_G)} = {G'[a'] | a' ∈ C_{G'}(p_{G'})}`
between APGs. -/
def approxRel (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
      ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
        descSubgraph hV g a = descSubgraph hV g' a') ∧
    (∀ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') →
      ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
        descSubgraph hV g a = descSubgraph hV g' a')

theorem approxRel_iff {g g' : V} :
    approxRel hV g g' ↔
      IsAPG hV g ∧ IsAPG hV g' ∧
        (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
          ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
            descSubgraph hV g a = descSubgraph hV g' a') ∧
        (∀ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') →
          ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
            descSubgraph hV g a = descSubgraph hV g' a') :=
  Iff.rfl

theorem approxRel_refl {g : V} (hg : IsAPG hV g) : approxRel hV g g :=
  ⟨hg, hg, fun a ha ↦ ⟨a, ha, rfl⟩, fun a ha ↦ ⟨a, ha, rfl⟩⟩

theorem approxRel_symm {g g' : V} (h : approxRel hV g g') : approxRel hV g' g :=
  ⟨h.2.1, h.1, fun a' ha' ↦ let ⟨a, ha, heq⟩ := h.2.2.2 a' ha'; ⟨a, ha, heq.symm⟩,
    fun a ha ↦ let ⟨a', ha', heq⟩ := h.2.2.1 a ha; ⟨a', ha', heq.symm⟩⟩

theorem approxRel_trans {g₁ g₂ g₃ : V} (h₁ : approxRel hV g₁ g₂) (h₂ : approxRel hV g₂ g₃) :
    approxRel hV g₁ g₃ := by
  refine ⟨h₁.1, h₂.2.1, fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := h₁.2.2.1 a ha
    obtain ⟨c, hc, hbc⟩ := h₂.2.2.1 b hb
    exact ⟨c, hc, hab.trans hbc⟩
  · obtain ⟨b, hb, hbc⟩ := h₂.2.2.2 c hc
    obtain ⟨a, ha, hab⟩ := h₁.2.2.2 b hb
    exact ⟨a, ha, hab.trans hbc⟩

theorem approxRel_descSubgraph_iff {g a₁ a₂ : V} (hg : IsAPG hV g)
    (ha₁ : a₁ ∈ₛ graphVert hV g) (ha₂ : a₂ ∈ₛ graphVert hV g) :
    approxRel hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) ↔
      graphChildren hV g a₁ = graphChildren hV g a₂ := by
  have ha₁_sub : a₁ ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha₁, reachableInGraph_self hV ha₁⟩
  have ha₂_sub : a₂ ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha₂, reachableInGraph_self hV ha₂⟩
  constructor
  · intro h
    refine ext_of_model hV fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have hb1 : b ∈ₛ graphChildren hV (descSubgraph hV g a₁)
          (graphPoint hV (descSubgraph hV g a₁)) := by
        rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub]
      obtain ⟨b', hb', heq⟩ := h.2.2.1 b hb1
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub] at hb'
      have hb_v : b ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
        ((setMem_graphChildren_iff hV).mp hb1).1
      have hb'_v : b' ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
        (setMem_graphVert_descSubgraph_iff hV).mpr
          ⟨((setMem_graphChildren_iff hV).mp hb').1,
           reachableInGraph_of_edge hV ha₂ ((setMem_graphChildren_iff hV).mp hb').1
             ((setMem_graphChildren_iff hV).mp hb').2⟩
      rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha₁ hb_v,
        descSubgraph_descSubgraph hV hg.isDirectedGraph ha₂ hb'_v] at heq
      rwa [descSubgraph_inj hV heq]
    · have hb2 : b ∈ₛ graphChildren hV (descSubgraph hV g a₂)
          (graphPoint hV (descSubgraph hV g a₂)) := by
        rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub]
      obtain ⟨b', hb', heq⟩ := h.2.2.2 b hb2
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub] at hb'
      have hb_v : b ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
        ((setMem_graphChildren_iff hV).mp hb2).1
      have hb'_v : b' ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
        (setMem_graphVert_descSubgraph_iff hV).mpr
          ⟨((setMem_graphChildren_iff hV).mp hb').1,
           reachableInGraph_of_edge hV ha₁ ((setMem_graphChildren_iff hV).mp hb').1
             ((setMem_graphChildren_iff hV).mp hb').2⟩
      rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha₁ hb'_v,
        descSubgraph_descSubgraph hV hg.isDirectedGraph ha₂ hb_v] at heq
      rwa [← descSubgraph_inj hV heq]
  · intro hch
    refine ⟨isAPG_descSubgraph hV hg.isDirectedGraph ha₁,
      isAPG_descSubgraph hV hg.isDirectedGraph ha₂, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub] at hb
      refine ⟨b, ?_, ?_⟩
      · rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub, ← hch]
      · have hb_g := ((setMem_graphChildren_iff hV).mp hb).1
        have hch_b := hb
        rw [hch] at hch_b
        have hb1 : b ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb_g,
            reachableInGraph_of_edge hV ha₁ hb_g ((setMem_graphChildren_iff hV).mp hb).2⟩
        have hb2 : b ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb_g,
            reachableInGraph_of_edge hV ha₂ hb_g ((setMem_graphChildren_iff hV).mp hch_b).2⟩
        rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha₁ hb1,
          descSubgraph_descSubgraph hV hg.isDirectedGraph ha₂ hb2]
    · rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub] at hb
      refine ⟨b, ?_, ?_⟩
      · rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub, hch]
      · have hb_g := ((setMem_graphChildren_iff hV).mp hb).1
        have hch_b := hb
        rw [← hch] at hch_b
        have hb1 : b ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb_g,
            reachableInGraph_of_edge hV ha₁ hb_g ((setMem_graphChildren_iff hV).mp hch_b).2⟩
        have hb2 : b ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb_g,
            reachableInGraph_of_edge hV ha₂ hb_g ((setMem_graphChildren_iff hV).mp hb).2⟩
        rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha₁ hb1,
          descSubgraph_descSubgraph hV hg.isDirectedGraph ha₂ hb2]

/-- An APG `g` is extensional if and only if it is `approxRel`-extensional. -/
theorem isGraphExt_iff_approxExt {g : V} :
    IsGraphExt hV g ↔
      IsAPG hV g ∧ ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
        approxRel hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂ := by
  refine and_congr_right fun hg ↦ forall₂_congr fun a₁ a₂ ↦
    imp_congr_right fun ha₁ ↦ imp_congr_right fun ha₂ ↦ ?_
  rw [approxRel_descSubgraph_iff hV hg ha₁ ha₂]

/-- An APG `g` is `≅`-extensional if isomorphic descendant subgraphs `g[a₁] ≅ g[a₂]` force
`a₁ = a₂`. -/
def IsGraphIsoExt (g : V) : Prop :=
  IsAPG hV g ∧
    ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
      IsGraphIso hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂

theorem isGraphIsoExt_iff {g : V} :
    IsGraphIsoExt hV g ↔
      IsAPG hV g ∧ ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
        IsGraphIso hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂ :=
  Iff.rfl

theorem isGraphIsoExt_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g')
    (hext : IsGraphIsoExt hV g') : IsGraphIsoExt hV g := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  refine ⟨hg, fun a₁ a₂ ha₁ ha₂ hiso_sub ↦ ?_⟩
  have h1 := isGraphIso_descSubgraph hV hg hg' hf ha₁
  have h2 := isGraphIso_descSubgraph hV hg hg' hf ha₂
  have hiso' := isGraphIso_trans hV (isGraphIso_trans hV (isGraphIso_symm hV h1) hiso_sub) h2
  have heq := hext.2 _ _
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₁).2
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₂).2 hiso'
  exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn a₁ a₂ ha₁ ha₂ heq

/-- Normality of an anti-foundation theory: every exact picture is `≅`-extensional. -/
def IsNormalAFA : Prop :=
  ∀ g : V, IsExactPic hV g → IsGraphIsoExt hV g

theorem isNormalAFA_iff : IsNormalAFA hV ↔ ∀ g : V, IsExactPic hV g → IsGraphIsoExt hV g :=
  Iff.rfl

/-- Normality holds if and only if every exact picture represents a unique set:
`G_X ≅ G_Y → X = Y`. -/
theorem isNormalAFA_iff_canonicalPic_inj :
    IsNormalAFA hV ↔
      ∀ x y : V, IsGraphIso hV (canonicalPic hV x) (canonicalPic hV y) → x = y := by
  constructor
  · intro hnorm x y hiso
    let z := pairSet hV x y
    have hzx : x ∈ₛ graphVert hV (canonicalPic hV z) := by
      rw [graphVert_canonicalPic]
      exact (isTransitiveSet_trcl hV (singletonSet hV z)).mem_trans
        (subset_trcl hV _ z ((setMem_singletonSet_iff hV).mpr rfl))
        ((setMem_pairSet_iff hV).mpr (Or.inl rfl))
    have hzy : y ∈ₛ graphVert hV (canonicalPic hV z) := by
      rw [graphVert_canonicalPic]
      exact (isTransitiveSet_trcl hV (singletonSet hV z)).mem_trans
        (subset_trcl hV _ z ((setMem_singletonSet_iff hV).mpr rfl))
        ((setMem_pairSet_iff hV).mpr (Or.inr rfl))
    have hgz_ext := hnorm (canonicalPic hV z) (isExactPic_canonicalPic hV z)
    rw [← descSubgraph_canonicalPic hV hzx, ← descSubgraph_canonicalPic hV hzy] at hiso
    exact hgz_ext.2 x y hzx hzy hiso
  · rintro hinj g ⟨z, hg, hgz, f, hf⟩
    refine ⟨hg, fun a₁ a₂ ha₁ ha₂ hiso_sub ↦ ?_⟩
    have hfa₁ := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₁).2
    have hfa₂ := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₂).2
    have h1 := isGraphIso_descSubgraph hV hg hgz hf ha₁
    have h2 := isGraphIso_descSubgraph hV hg hgz hf ha₂
    rw [descSubgraph_canonicalPic hV hfa₁] at h1
    rw [descSubgraph_canonicalPic hV hfa₂] at h2
    have hiso_can := isGraphIso_trans hV (isGraphIso_trans hV (isGraphIso_symm hV h1) hiso_sub) h2
    exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn a₁ a₂ ha₁ ha₂
      (hinj _ _ hiso_can)

end ExtensionalAndNormal

/-! ### 5. Universe-free syntactic formulas and `ZFSet` witnesses -/

namespace BoundedFormula

/-- Universe-free formula asserting `g = canonicalPic hV x` (context `0:g, 1:x`). -/
def eqCanonicalPicB2 : Language.set.BoundedFormula Empty 2 :=
  -- 0:g, 1:x, 2:sx={x}, 3:vert=trcl(sx), 4:edge
  let edgeSpec : Language.set.BoundedFormula Empty 5 :=
    ((bmem (Fin.last 5) (Fin.last 4).castSucc).iff
      (bdExB (Fin.last 3).castSucc.castSucc
        (bdExB (Fin.last 3).castSucc.castSucc.castSucc
          (bmem (Fin.last 7) (Fin.last 6).castSucc ⊓
           isPairB (Fin.last 5).castSucc.castSucc (Fin.last 6).castSucc
             (Fin.last 7))))).all
  let body : Language.set.BoundedFormula Empty 4 :=
    letExistsB edgeSpec
      (isTripleB (0 : Fin 2).castSucc.castSucc.castSucc (Fin.last 3).castSucc
        (Fin.last 4) (1 : Fin 2).castSucc.castSucc.castSucc)
  letExistsB (isPairSetB (Fin.last 2) (1 : Fin 2).castSucc (1 : Fin 2).castSucc)
    (letExistsB (eqTrclB (Fin.last 3) (Fin.last 2).castSucc) body)

/-- Universe-free formula asserting `g = canonicalPic hV x` in context `Fin n`. -/
def eqCanonicalPicB {n : ℕ} (g x : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 eqCanonicalPicB2 g x

@[simp]
theorem realize_eqCanonicalPicB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqCanonicalPicB g x).Realize v xs ↔ xs g = canonicalPic hV (xs x) := by
  simp only [eqCanonicalPicB, realize_plug2, eqCanonicalPicB2, realize_letExistsB,
    realize_isPairSetB, realize_eqTrclB hV, realize_all, realize_iff, realize_bmem, realize_bdExB,
    realize_inf, realize_isPairB_iff_isKuratowskiPair, realize_isTripleB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨sx, hsx, vert, hvert, edge, hedge, q, rfl, htr⟩
    have hsx_eq : sx = singletonSet hV (xs x) := ext_of_model hV fun z ↦
      (hsx z).trans (by rw [setMem_singletonSet_iff, or_self])
    subst hsx_eq; subst hvert
    have hedge_eq : edge = graphEdge hV (canonicalPic hV (xs x)) := by
      refine ext_of_model hV fun p ↦ (hedge p).trans ?_
      constructor
      · rintro ⟨a, ha, b, hb, hba, rfl⟩
        exact (kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨ha, hb, hba⟩
      · intro hp
        obtain ⟨a, b, ha, hb, rfl⟩ :=
          ((isRelOn_iff hV).mp (isDirectedGraph_canonicalPic hV (xs x)).edge_isRelOn) p hp
        have hba := ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp hp).2.2
        exact ⟨a, by rw [← graphVert_canonicalPic]; exact ha,
          b, by rw [← graphVert_canonicalPic]; exact hb, hba, rfl⟩
    calc xs g
        = mkGraph hV (trcl hV (singletonSet hV (xs x)))
            (graphEdge hV (canonicalPic hV (xs x))) (xs x) := by rw [htr, hedge_eq, mkGraph_def]
      _ = mkGraph hV (graphVert hV (canonicalPic hV (xs x)))
            (graphEdge hV (canonicalPic hV (xs x))) (graphPoint hV (canonicalPic hV (xs x))) := by
            rw [graphVert_canonicalPic, graphPoint_canonicalPic]
      _ = canonicalPic hV (xs x) := (isDirectedGraph_canonicalPic hV (xs x)).mkGraph_eq
  · intro hg
    let sx := singletonSet hV (xs x)
    let vert := trcl hV sx
    let edge := graphEdge hV (canonicalPic hV (xs x))
    refine ⟨sx, fun z ↦ by rw [setMem_singletonSet_iff, or_self], vert, rfl, edge, fun p ↦ ?_,
      kuratowskiPair hV vert edge, rfl, ?_⟩
    · constructor
      · intro hp
        obtain ⟨a, b, ha, hb, rfl⟩ :=
          ((isRelOn_iff hV).mp (isDirectedGraph_canonicalPic hV (xs x)).edge_isRelOn) p hp
        have hba := ((kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mp hp).2.2
        rw [graphVert_canonicalPic] at ha hb
        exact ⟨a, ha, b, hb, hba, rfl⟩
      · rintro ⟨a, ha, b, hb, hba, rfl⟩
        exact (kuratowskiPair_mem_graphEdge_canonicalPic_iff hV).mpr ⟨ha, hb, hba⟩
    · calc xs g
          = canonicalPic hV (xs x) := hg
        _ = mkGraph hV (graphVert hV (canonicalPic hV (xs x)))
              (graphEdge hV (canonicalPic hV (xs x))) (graphPoint hV (canonicalPic hV (xs x))) :=
              (isDirectedGraph_canonicalPic hV (xs x)).mkGraph_eq.symm
        _ = kuratowskiPair hV (kuratowskiPair hV vert edge) (xs x) := by
              rw [graphVert_canonicalPic, graphPoint_canonicalPic, mkGraph_def]

/-- Universe-free formula asserting `IsExactPicOf hV g x` in context `Fin n`. -/
def isExactPicOfB {n : ℕ} (g x : Fin n) : Language.set.BoundedFormula Empty n :=
  letExistsB (eqCanonicalPicB (Fin.last n) x.castSucc) (isGraphIsoB g.castSucc (Fin.last n))

@[simp]
theorem realize_isExactPicOfB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isExactPicOfB g x).Realize v xs ↔ IsExactPicOf hV (xs g) (xs x) := by
  simp only [isExactPicOfB, realize_letExistsB, realize_eqCanonicalPicB hV, realize_isGraphIsoB hV,
    Fin.snoc_last, Fin.snoc_castSucc, isExactPicOf_iff]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨canonicalPic hV (xs x), rfl, h⟩⟩

/-- Universe-free formula asserting `IsExactPic hV g` in context `Fin n`. -/
def isExactPicB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  (isExactPicOfB g.castSucc (Fin.last n)).ex

@[simp]
theorem realize_isExactPicB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isExactPicB g).Realize v xs ↔ IsExactPic hV (xs g) := by
  simp [isExactPicB, isExactPic_iff, isExactPicOf_iff]

/-- Universe-free formula asserting `approxRel hV (xs 0) (xs 1)`. -/
def approxRelB2 : Language.set.BoundedFormula Empty 2 :=
  -- 0:g, 1:g', 2:pg, 3:pg', 4:cg, 5:cg'
  let dir1 : Language.set.BoundedFormula Empty 6 :=
    bdAllB (Fin.last 4).castSucc
      (bdExB (Fin.last 5).castSucc
        (letExistsB (eqDescSubgraphB (Fin.last 8)
            (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
            (Fin.last 6).castSucc.castSucc)
          (eqDescSubgraphB (Fin.last 8)
            (1 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
            (Fin.last 7).castSucc)))
  let dir2 : Language.set.BoundedFormula Empty 6 :=
    bdAllB (Fin.last 5)
      (bdExB (Fin.last 4).castSucc.castSucc
        (letExistsB (eqDescSubgraphB (Fin.last 8)
            (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
            (Fin.last 7).castSucc)
          (eqDescSubgraphB (Fin.last 8)
            (1 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
            (Fin.last 6).castSucc.castSucc)))
  isAPGB 0 ⊓ isAPGB 1 ⊓
    letExistsB (eqGraphPointB (Fin.last 2) (0 : Fin 2).castSucc)
      (letExistsB (eqGraphPointB (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
        (letExistsB (eqGraphChildrenB (Fin.last 4) (0 : Fin 2).castSucc.castSucc.castSucc
            (Fin.last 2).castSucc.castSucc)
          (letExistsB (eqGraphChildrenB (Fin.last 5)
              (1 : Fin 2).castSucc.castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc)
            (dir1 ⊓ dir2))))

/-- Universe-free formula asserting `approxRel hV g g'` in context `Fin n`. -/
def approxRelB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 approxRelB2 g g'

@[simp]
theorem realize_approxRelB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (approxRelB g g').Realize v xs ↔ approxRel hV (xs g) (xs g') := by
  simp only [approxRelB, realize_plug2, approxRelB2, realize_inf, realize_isAPGB hV,
    realize_letExistsB, realize_eqGraphPointB hV, realize_eqGraphChildrenB hV, realize_bdAllB,
    realize_bdExB, realize_eqDescSubgraphB hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, approxRel_iff]
  constructor
  · rintro ⟨⟨hg, hg'⟩, pg, rfl, pg', rfl, cg, rfl, cg', rfl, h1, h2⟩
    refine ⟨hg, hg', fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
    · obtain ⟨a', ha', d, rfl, hd'⟩ := h1 a ha
      exact ⟨a', ha', hd'⟩
    · obtain ⟨a, ha, d, rfl, hd'⟩ := h2 a' ha'
      exact ⟨a, ha, hd'⟩
  · rintro ⟨hg, hg', h1, h2⟩
    refine ⟨⟨hg, hg'⟩, graphPoint hV (xs g), rfl, graphPoint hV (xs g'), rfl,
      graphChildren hV (xs g) (graphPoint hV (xs g)), rfl,
      graphChildren hV (xs g') (graphPoint hV (xs g')), rfl, fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
    · obtain ⟨a', ha', heq⟩ := h1 a ha
      exact ⟨a', ha', descSubgraph hV (xs g) a, rfl, heq⟩
    · obtain ⟨a, ha, heq⟩ := h2 a' ha'
      exact ⟨a, ha, descSubgraph hV (xs g) a, rfl, heq⟩

/-- Universe-free formula asserting `IsGraphExt hV g` in context `Fin n`. -/
def isGraphExtB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  let body : Language.set.BoundedFormula Empty 2 :=
    -- 0:g, 1:vg
    bdAllB (Fin.last 1)
      (bdAllB (Fin.last 1).castSucc
        (letExistsB (eqGraphChildrenB (Fin.last 4) (0 : Fin 2).castSucc.castSucc.castSucc
            (Fin.last 2).castSucc.castSucc)
          (eqGraphChildrenB (Fin.last 4) (0 : Fin 2).castSucc.castSucc.castSucc
            (Fin.last 3).castSucc ⟹
          beq (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc)))
  plug1 (isAPGB 0 ⊓ letExistsB (eqGraphVertB (Fin.last 1) (0 : Fin 1).castSucc) body) g

@[simp]
theorem realize_isGraphExtB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isGraphExtB g).Realize v xs ↔ IsGraphExt hV (xs g) := by
  simp only [isGraphExtB, realize_plug1, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_bdAllB, realize_eqGraphChildrenB hV, realize_imp,
    realize_beq, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, isGraphExt_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, h⟩ a₁ a₂ ha₁ ha₂ hch ↦ ?_,
    fun h ↦ ⟨graphVert hV (xs g), rfl, fun a₁ ha₁ a₂ ha₂ ↦
      ⟨graphChildren hV (xs g) a₁, rfl, fun hch ↦ h a₁ a₂ ha₁ ha₂ hch⟩⟩⟩
  obtain ⟨c, hc1, himp⟩ := h a₁ (hvg.symm ▸ ha₁) a₂ (hvg.symm ▸ ha₂)
  exact himp (hc1.trans hch)

/-- Universe-free formula asserting `IsGraphIsoExt hV g` in context `Fin n`. -/
def isGraphIsoExtB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  let body : Language.set.BoundedFormula Empty 2 :=
    -- 0:g, 1:vg
    bdAllB (Fin.last 1)
      (bdAllB (Fin.last 1).castSucc
        (letExistsB (eqDescSubgraphB (Fin.last 4) (0 : Fin 2).castSucc.castSucc.castSucc
            (Fin.last 2).castSucc.castSucc)
          (letExistsB (eqDescSubgraphB (Fin.last 5)
              (0 : Fin 2).castSucc.castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc)
            (isGraphIsoB (Fin.last 4).castSucc (Fin.last 5) ⟹
              beq (Fin.last 2).castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc))))
  plug1 (isAPGB 0 ⊓ letExistsB (eqGraphVertB (Fin.last 1) (0 : Fin 1).castSucc) body) g

@[simp]
theorem realize_isGraphIsoExtB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isGraphIsoExtB g).Realize v xs ↔ IsGraphIsoExt hV (xs g) := by
  simp only [isGraphIsoExtB, realize_plug1, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_bdAllB, realize_eqDescSubgraphB hV, realize_imp,
    realize_isGraphIsoB hV, realize_beq, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    isGraphIsoExt_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, h⟩ a₁ a₂ ha₁ ha₂ hiso ↦ ?_,
    fun h ↦ ⟨graphVert hV (xs g), rfl, fun a₁ ha₁ a₂ ha₂ ↦
      ⟨descSubgraph hV (xs g) a₁, rfl, descSubgraph hV (xs g) a₂, rfl,
        fun hiso ↦ h a₁ a₂ ha₁ ha₂ hiso⟩⟩⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, himp⟩ := h a₁ (hvg.symm ▸ ha₁) a₂ (hvg.symm ▸ ha₂)
  exact himp (hd₁.symm ▸ hd₂.symm ▸ hiso)

end BoundedFormula

theorem UniformFODef.eq_canonicalPic {n : ℕ} (g x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs g = canonicalPic hV (xs x)) :=
  (UniformFODef.of_formula (BoundedFormula.eqCanonicalPicB g x)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqCanonicalPicB hV g x _ _

theorem UniformFODef.isExactPicOf {n : ℕ} (g x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsExactPicOf hV (xs g) (xs x)) :=
  (UniformFODef.of_formula (BoundedFormula.isExactPicOfB g x)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isExactPicOfB hV g x _ _

theorem UniformFODef.isExactPic {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsExactPic hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.isExactPicB g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isExactPicB hV g _ _

theorem UniformFODef.approxRel {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ approxRel hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.approxRelB g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_approxRelB hV g g' _ _

theorem UniformFODef.isGraphExt {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsGraphExt hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.isGraphExtB g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isGraphExtB hV g _ _

theorem UniformFODef.isGraphIsoExt {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsGraphIsoExt hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.isGraphIsoExtB g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isGraphIsoExtB hV g _ _

/-- Universe-free sentence expressing normality: every exact picture is `≅`-extensional. -/
def isNormalAFASentence : Language.set.Sentence :=
  (BoundedFormula.isExactPicB (Fin.last 0) ⟹ BoundedFormula.isGraphIsoExtB (Fin.last 0)).all

@[simp]
theorem realize_isNormalAFASentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) :
    (V ⊨ isNormalAFASentence) ↔ IsNormalAFA hV := by
  simp only [Sentence.Realize, Formula.Realize, isNormalAFASentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_isExactPicB hV,
    BoundedFormula.realize_isGraphIsoExtB hV, Fin.snoc_last, isNormalAFA_iff]

/-- Concrete positive and negative `ZFSet` witnesses for canonical pictures, exact pictures,
extensionality, and `approxRel`. -/
theorem zfset_graphPictures_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let x0 := emptySet hZF
    let x1 := succSet hZF x0
    let x2 := succSet hZF x1
    let gNonExt := mkGraph hZF (insertSet hZF x0 (pairSet hZF x1 x2))
      (pairSet hZF (kuratowskiPair hZF x0 x1) (kuratowskiPair hZF x0 x2)) x0
    IsExactPic hZF (canonicalPic hZF x0) ∧
      IsGraphExt hZF (canonicalPic hZF x0) ∧
      IsGraphIsoExt hZF (canonicalPic hZF x0) ∧
      approxRel hZF (canonicalPic hZF x0) (canonicalPic hZF x0) ∧
      IsAPG hZF gNonExt ∧
      ¬ IsGraphExt hZF gNonExt ∧
      ¬ IsExactPic hZF gNonExt ∧
      ¬ IsGraphIsoExt hZF gNonExt := by
  intro hZF x0 x1 x2 gNonExt
  have hx0_ne_x1 : x0 ≠ x1 := fun h ↦ by
    have hm : x0 ∈ₛ x1 := (setMem_succSet_iff hZF).mpr (Or.inr rfl)
    rw [← h] at hm
    exact not_setMem_emptySet hZF x0 hm
  have hx0_ne_x2 : x0 ≠ x2 := fun h ↦ by
    have hm : x0 ∈ₛ x2 := (setMem_succSet_iff hZF).mpr
      (Or.inl ((setMem_succSet_iff hZF).mpr (Or.inr rfl)))
    rw [← h] at hm
    exact not_setMem_emptySet hZF x0 hm
  have hx1_ne_x2 : x1 ≠ x2 := fun h ↦ by
    have hm : x1 ∈ₛ x2 := (setMem_succSet_iff hZF).mpr (Or.inr rfl)
    rw [← h] at hm
    exact mem_omegaSet_notMem_self hZF (succSet_mem_omegaSet hZF (emptySet_mem_omegaSet hZF)) hm
  have hv0 : x0 ∈ₛ graphVert hZF gNonExt := by
    rw [graphVert_mkGraph, setMem_insertSet_iff]; exact Or.inl rfl
  have hv1 : x1 ∈ₛ graphVert hZF gNonExt := by
    rw [graphVert_mkGraph, setMem_insertSet_iff, setMem_pairSet_iff]; exact Or.inr (Or.inl rfl)
  have hv2 : x2 ∈ₛ graphVert hZF gNonExt := by
    rw [graphVert_mkGraph, setMem_insertSet_iff, setMem_pairSet_iff]; exact Or.inr (Or.inr rfl)
  have hapg : IsAPG hZF gNonExt := isAPG_mkGraph hZF ((isRelOn_iff hZF).mpr fun p hp ↦ by
    rw [setMem_pairSet_iff] at hp
    have hv0' : x0 ∈ₛ insertSet hZF x0 (pairSet hZF x1 x2) := by
      rw [setMem_insertSet_iff]; exact Or.inl rfl
    have hv1' : x1 ∈ₛ insertSet hZF x0 (pairSet hZF x1 x2) := by
      rw [setMem_insertSet_iff, setMem_pairSet_iff]; exact Or.inr (Or.inl rfl)
    have hv2' : x2 ∈ₛ insertSet hZF x0 (pairSet hZF x1 x2) := by
      rw [setMem_insertSet_iff, setMem_pairSet_iff]; exact Or.inr (Or.inr rfl)
    rcases hp with rfl | rfl
    · exact ⟨x0, x1, hv0', hv1', rfl⟩
    · exact ⟨x0, x2, hv0', hv2', rfl⟩)
    (by rw [setMem_insertSet_iff]; exact Or.inl rfl) fun a ha ↦ by
      have ha' : a ∈ₛ graphVert hZF gNonExt := by rw [graphVert_mkGraph]; exact ha
      have hv0' : x0 ∈ₛ graphVert hZF gNonExt := hv0
      rw [setMem_insertSet_iff, setMem_pairSet_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact reachableInGraph_self hZF hv0'
      · exact reachableInGraph_of_edge hZF hv0' ha'
          (by rw [graphEdge_mkGraph, setMem_pairSet_iff]; exact Or.inl rfl)
      · exact reachableInGraph_of_edge hZF hv0' ha'
          (by rw [graphEdge_mkGraph, setMem_pairSet_iff]; exact Or.inr rfl)
  have hch_empty : ∀ y : ZFSet.{u}, (y = x1 ∨ y = x2) → y ∈ₛ graphVert hZF gNonExt →
      graphChildren hZF gNonExt y = emptySet hZF := by
    intro y hy _
    refine ext_of_model hZF fun z ↦
      ⟨fun hz ↦ ?_, fun hz ↦ (not_setMem_emptySet hZF z hz).elim⟩
    obtain ⟨-, hed⟩ := (setMem_graphChildren_iff hZF).mp hz
    rw [graphEdge_mkGraph, setMem_pairSet_iff] at hed
    rcases hy with rfl | rfl <;> rcases hed with heq | heq
    · exact (hx0_ne_x1 ((kuratowskiPair_inj hZF).mp heq).1.symm).elim
    · exact (hx0_ne_x1 ((kuratowskiPair_inj hZF).mp heq).1.symm).elim
    · exact (hx0_ne_x2 ((kuratowskiPair_inj hZF).mp heq).1.symm).elim
    · exact (hx0_ne_x2 ((kuratowskiPair_inj hZF).mp heq).1.symm).elim
  have hnot_ext : ¬ IsGraphExt hZF gNonExt := fun hext ↦ by
    have hch1 := hch_empty x1 (Or.inl rfl) hv1
    have hch2 := hch_empty x2 (Or.inr rfl) hv2
    exact hx1_ne_x2 (hext.2 x1 x2 hv1 hv2 (hch1.trans hch2.symm))
  have hcan_iso_ext : IsGraphIsoExt hZF (canonicalPic hZF x0) := by
    refine ⟨isAPG_canonicalPic hZF x0, fun a₁ a₂ ha₁ ha₂ _ ↦ ?_⟩
    rw [graphVert_canonicalPic, trcl_singletonSet, trcl_emptySet, setMem_unionSet_iff,
      setMem_singletonSet_iff] at ha₁ ha₂
    rcases ha₁ with rfl | h1
    · rcases ha₂ with rfl | h2
      · rfl
      · exact (not_setMem_emptySet hZF a₂ h2).elim
    · exact (not_setMem_emptySet hZF a₁ h1).elim
  have hnot_iso_ext : ¬ IsGraphIsoExt hZF gNonExt := fun hext ↦ by
    have hv_sub1 : ∀ a : ZFSet.{u},
        a ∈ₛ graphVert hZF (descSubgraph hZF gNonExt x1) ↔ a = x1 := fun a ↦ by
      rw [setMem_graphVert_descSubgraph_iff]
      constructor
      · rintro ⟨_, n, v, hn, _, hv0, hvn, hvEdge⟩
        by_contra hne
        have hn_ne : n ≠ emptySet hZF := fun h0 ↦ hne (by rw [← hvn, h0, hv0])
        have h0_in : emptySet hZF ∈ₛ n := by
          rcases mem_omegaSet_trichotomy hZF (emptySet_mem_omegaSet hZF) hn with h | h | h
          · exact h
          · exact (hn_ne h.symm).elim
          · exact (not_setMem_emptySet hZF _ h).elim
        have he0 := hvEdge (emptySet hZF) h0_in
        rw [hv0, graphEdge_mkGraph, setMem_pairSet_iff] at he0
        rcases he0 with h | h
        · exact hx0_ne_x1 ((kuratowskiPair_inj hZF).mp h).1.symm
        · exact hx0_ne_x1 ((kuratowskiPair_inj hZF).mp h).1.symm
      · rintro rfl; exact ⟨hv1, reachableInGraph_self hZF hv1⟩
    have hv_sub2 : ∀ a : ZFSet.{u},
        a ∈ₛ graphVert hZF (descSubgraph hZF gNonExt x2) ↔ a = x2 := fun a ↦ by
      rw [setMem_graphVert_descSubgraph_iff]
      constructor
      · rintro ⟨_, n, v, hn, _, hv0, hvn, hvEdge⟩
        by_contra hne
        have hn_ne : n ≠ emptySet hZF := fun h0 ↦ hne (by rw [← hvn, h0, hv0])
        have h0_in : emptySet hZF ∈ₛ n := by
          rcases mem_omegaSet_trichotomy hZF (emptySet_mem_omegaSet hZF) hn with h | h | h
          · exact h
          · exact (hn_ne h.symm).elim
          · exact (not_setMem_emptySet hZF _ h).elim
        have he0 := hvEdge (emptySet hZF) h0_in
        rw [hv0, graphEdge_mkGraph, setMem_pairSet_iff] at he0
        rcases he0 with h | h
        · exact hx0_ne_x2 ((kuratowskiPair_inj hZF).mp h).1.symm
        · exact hx0_ne_x2 ((kuratowskiPair_inj hZF).mp h).1.symm
      · rintro rfl; exact ⟨hv2, reachableInGraph_self hZF hv2⟩
    let f12 := singletonSet hZF (kuratowskiPair hZF x1 x2)
    have hf12_iso :
        IsGraphIso hZF (descSubgraph hZF gNonExt x1) (descSubgraph hZF gNonExt x2) := by
      refine ⟨isAPG_descSubgraph hZF hapg.isDirectedGraph hv1,
        isAPG_descSubgraph hZF hapg.isDirectedGraph hv2, f12, ?_, ?_, fun a b ha hb ↦ ?_⟩
      · refine (isBijInto_iff hZF).mpr ⟨(isMapInto_iff hZF).mpr ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩,
            fun a₁ a₂ y _ _ h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
        · rw [setMem_singletonSet_iff] at hp
          exact ⟨x1, x2, (hv_sub1 x1).mpr rfl, (hv_sub2 x2).mpr rfl, hp⟩
        · rw [hv_sub1] at ha; subst ha
          refine ⟨x2, (setMem_singletonSet_iff hZF).mpr rfl, fun y hy ↦ ?_⟩
          dsimp only at hy
          rw [setMem_singletonSet_iff] at hy
          exact ((kuratowskiPair_inj hZF).mp hy).2
        · rw [setMem_singletonSet_iff] at h1 h2
          exact ((kuratowskiPair_inj hZF).mp h1).1.trans ((kuratowskiPair_inj hZF).mp h2).1.symm
        · rw [hv_sub2] at hb; subst hb
          exact ⟨x1, (hv_sub1 x1).mpr rfl, (setMem_singletonSet_iff hZF).mpr rfl⟩
      · have hf12_map : IsMapInto hZF f12 (graphVert hZF (descSubgraph hZF gNonExt x1))
            (graphVert hZF (descSubgraph hZF gNonExt x2)) :=
          (isMapInto_iff hZF).mpr ⟨fun p hp ↦ by
            rw [setMem_singletonSet_iff] at hp
            exact ⟨x1, x2, (hv_sub1 x1).mpr rfl, (hv_sub2 x2).mpr rfl, hp⟩,
            fun a ha ↦ by
              rw [hv_sub1] at ha; subst ha
              exact ⟨x2, (setMem_singletonSet_iff hZF).mpr rfl, fun y hy ↦ by
                dsimp only at hy
                rw [setMem_singletonSet_iff] at hy; exact ((kuratowskiPair_inj hZF).mp hy).2⟩⟩
        rw [graphPoint_descSubgraph, graphPoint_descSubgraph]
        exact fnApp_eq_of_mem hZF (isMapInto_isFn hZF hf12_map)
          ((setMem_singletonSet_iff hZF).mpr rfl)
      · rw [hv_sub1] at ha hb; subst ha; subst hb
        have hch1 := hch_empty x1 (Or.inl rfl) hv1
        have hch2 := hch_empty x2 (Or.inr rfl) hv2
        constructor
        · intro hed
          have hed1 := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hZF).mp hed).1
          have hmem : x1 ∈ₛ graphChildren hZF gNonExt x1 :=
            (setMem_graphChildren_iff hZF).mpr ⟨hv1, hed1⟩
          rw [hch1] at hmem; exact (not_setMem_emptySet hZF x1 hmem).elim
        · intro hed
          have hed2 := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hZF).mp hed).1
          have hfx1 : fnApp hZF f12 x1 = x2 := by
            have hfn : IsFn hZF f12 :=
              ⟨fun p hp ↦ ⟨x1, x2, (setMem_singletonSet_iff hZF).mp hp⟩, fun u y₁ y₂ h1 h2 ↦ by
                rw [setMem_singletonSet_iff] at h1 h2
                exact ((kuratowskiPair_inj hZF).mp h1).2.trans
                  ((kuratowskiPair_inj hZF).mp h2).2.symm⟩
            exact fnApp_eq_of_mem hZF hfn ((setMem_singletonSet_iff hZF).mpr rfl)
          rw [hfx1] at hed2
          have hmem : x2 ∈ₛ graphChildren hZF gNonExt x2 :=
            (setMem_graphChildren_iff hZF).mpr ⟨hv2, hed2⟩
          rw [hch2] at hmem; exact (not_setMem_emptySet hZF x2 hmem).elim
    exact hx1_ne_x2 (hext.2 x1 x2 hv1 hv2 hf12_iso)
  exact ⟨isExactPic_canonicalPic hZF x0, isGraphExt_canonicalPic hZF x0, hcan_iso_ext,
    approxRel_refl hZF (isAPG_canonicalPic hZF x0), hapg, hnot_ext,
    fun hex ↦ hnot_ext (isExactPic_isGraphExt hZF hex), hnot_iso_ext⟩

end FirstOrder.Language
