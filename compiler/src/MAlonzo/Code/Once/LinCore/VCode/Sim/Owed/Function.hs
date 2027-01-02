{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Sim.Owed.Function where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Relation
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Sim.Owed.Function._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.LF∙
d_LF'8729'_24 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_24 ~v0 ~v1 ~v2 = du_LF'8729'_24
du_LF'8729'_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_24
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Sim.Owed.Function._.LTm
d_LTm_26 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_26 = erased
-- Once.LinCore.VCode.Sim.Owed.Function._.Tm
d_Tm_30 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.lentOn
d_lentOn_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_32 ~v0 ~v1 ~v2 = du_lentOn_32
du_lentOn_32 :: Bool
du_lentOn_32
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Sim.Owed.Function._.shapeF
d_shapeF_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_34 ~v0 ~v1 ~v2 = du_shapeF_34
du_shapeF_34 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_34
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Sim.Owed.Function._.monoidFold?
d_monoidFold'63'_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_monoidFold'63'_130 v0 ~v1 ~v2 = du_monoidFold'63'_130 v0
du_monoidFold'63'_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_monoidFold'63'_130 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.BSig
d_BSig_134 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.Key
d_Key_138 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.BSig.cod
d_cod_148 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_148 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.BSig.dom
d_dom_150 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_150 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.BSig.top
d_top_152 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_152 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ
d_Univ_182 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.allK
d_allK_186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_186 ~v0 ~v1 ~v2 = du_allK_186
du_allK_186 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_186
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3420
-- Once.LinCore.VCode.Sim.Owed.Function._.univ
d_univ_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
d_univ_188 v0 ~v1 v2 = du_univ_188 v0 v2
du_univ_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
du_univ_188 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Sim.Owed.Function._.In.lookupA
d_lookupA_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
d_lookupA_278 ~v0 ~v1 ~v2 = du_lookupA_278
du_lookupA_278 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
du_lookupA_278 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_lookupA_6590 v1 v2 v4
-- Once.LinCore.VCode.Sim.Owed.Function._.ProgramW.blocks-all
d_blocks'45'all_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_blocks'45'all_370 v0 ~v1 v2 = du_blocks'45'all_370 v0 v2
du_blocks'45'all_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_blocks'45'all_370 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'all_6980
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Owed.Function._.ProgramW.blocks-in
d_blocks'45'in_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
d_blocks'45'in_372 v0 ~v1 v2 = du_blocks'45'in_372 v0 v2
du_blocks'45'in_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
du_blocks'45'in_372 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6984
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Owed.Function._.ProgramW.ncty
d_ncty_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_384 v0 ~v1 v2 = du_ncty_384 v0 v2
du_ncty_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_384 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944 (coe v0)
      (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.cts
d_cts_400 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_400 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3132 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.cts⊆
d_cts'8838'_402 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_402 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3136 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.keys
d_keys_404 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_404 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3122 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.lct
d_lct_406 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_406 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3142 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.nus
d_nus_408 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_408 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3126 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.obs
d_obs_410 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_410 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3128 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.ops
d_ops_412 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_412 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3130 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.tys
d_tys_414 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_414 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3124 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.Univ.tys-cl
d_tys'45'cl_416 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_416 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3140 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.idx
d_idx_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_idx_420 ~v0 ~v1 ~v2 = du_idx_420
du_idx_420 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_idx_420 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Lower.du_idx_844 v2 v3
-- Once.LinCore.VCode.Sim.Owed.Function._.nameA
d_nameA_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameA_422 ~v0 ~v1 ~v2 = du_nameA_422
du_nameA_422 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameA_422 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameA_818
-- Once.LinCore.VCode.Sim.Owed.Function._.nameOf
d_nameOf_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_424 ~v0 ~v1 ~v2 = du_nameOf_424
du_nameOf_424 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_424 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun
d_VFun_428 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Owed.Function._.Machine.findFn
d_findFn_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_454 ~v0 ~v1 ~v2 = du_findFn_454
du_findFn_454 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_454 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1040 v5 v6
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.arms
d_arms_500 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_500 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.blocks
d_blocks_502 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_502 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.entry
d_entry_504 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_504 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.frame
d_frame_506 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_506 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.name
d_name_508 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_508 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.params
d_params_510 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_510 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.VFun.retw
d_retw_512 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_512 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.muLay
d_muLay_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2550
d_muLay_518 ~v0 ~v1 ~v2 = du_muLay_518
du_muLay_518 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2550
du_muLay_518
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2558
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.accFn₀
d_accFn'8320'_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accFn'8320'_550 v0 ~v1 v2 = du_accFn'8320'_550 v0 v2
du_accFn'8320'_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_accFn'8320'_550 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_5016
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.accNamed
d_accNamed_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accNamed_554 ~v0 ~v1 ~v2 = du_accNamed_554
du_accNamed_554 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_accNamed_554 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_accNamed_11948 v2
      v3
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.blockFun
d_blockFun_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_blockFun_602 v0 ~v1 v2 = du_blockFun_602 v0 v2
du_blockFun_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_blockFun_602 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_13154
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.lentFoldFun
d_lentFoldFun_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentFoldFun_708 ~v0 ~v1 ~v2 = du_lentFoldFun_708
du_lentFoldFun_708 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_lentFoldFun_708 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentFoldFun_7630
      v2 v3 v4
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.lowBlock
d_lowBlock_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lowBlock_752 v0 ~v1 v2 = du_lowBlock_752 v0 v2
du_lowBlock_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_lowBlock_752 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lowBlock_6732
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.monoidFoldFun
d_monoidFoldFun_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_774 ~v0 ~v1 ~v2 = du_monoidFoldFun_774
du_monoidFoldFun_774 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_774 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_6900
      v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.named
d_named_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_named_782 ~v0 ~v1 ~v2 = du_named_782
du_named_782 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_named_782 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_named_7694 v2 v3
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.recForm
d_recForm_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recForm_828 v0 ~v1 v2 = du_recForm_828 v0 v2
du_recForm_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_recForm_828 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recForm_7690
      (coe v0) (coe v1) v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.recNamed
d_recNamed_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_recNamed_834 ~v0 ~v1 ~v2 = du_recNamed_834
du_recNamed_834 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_recNamed_834 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recNamed_12222 v2
      v3
-- Once.LinCore.VCode.Sim.Owed.Function._.Lowering.recWrap
d_recWrap_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_recWrap_836 ~v0 ~v1 ~v2 = du_recWrap_836
du_recWrap_836 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_recWrap_836 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recWrap_7692 v2 v3
      v4
-- Once.LinCore.VCode.Sim.Owed.Function._.ProgramV.funsOf
d_funsOf_2202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_funsOf_2202 v0 ~v1 v2 = du_funsOf_2202 v0 v2
du_funsOf_2202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_funsOf_2202 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_funsOf_15156
      (coe v0) (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Sim.Owed.Function._.ProgramV.vprog
d_vprog_2218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_vprog_2218 v0 ~v1 v2 = du_vprog_2218 v0 v2
du_vprog_2218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_vprog_2218 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_15224
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Owed.Function._.wsz
d_wsz_2224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_2224 ~v0 ~v1 ~v2 = du_wsz_2224
du_wsz_2224 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_2224 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Sim.Owed.Function._.NotArm
d_NotArm_2228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NotArm_2228 = erased
-- Once.LinCore.VCode.Sim.Owed.Function._.NotSum
d_NotSum_2230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NotSum_2230 = erased
-- Once.LinCore.VCode.Sim.Owed.Function._.lentRead
d_lentRead_2234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_lentRead_2234 v0 ~v1 ~v2 = du_lentRead_2234 v0
du_lentRead_2234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_lentRead_2234 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.d_lentRead_936
      (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.LIST
d_LIST_2238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_2238 ~v0 ~v1 ~v2 = du_LIST_2238
du_LIST_2238 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_2238
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Sim.Owed.Function._.listOn
d_listOn_2244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_listOn_2244 v0 ~v1 ~v2 = du_listOn_2244 v0
du_listOn_2244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_listOn_2244 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2734
      (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.recOn
d_recOn_2246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_recOn_2246 v0 ~v1 ~v2 = du_recOn_2246 v0
du_recOn_2246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_recOn_2246 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2694
      (coe v0)
-- Once.LinCore.VCode.Sim.Owed.Function._.nameR
d_nameR_2252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameR_2252 ~v0 ~v1 ~v2 = du_nameR_2252
du_nameR_2252 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameR_2252 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameR_816
-- Once.LinCore.VCode.Sim.Owed.Function.GV._.U
d_U_2268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
d_U_2268 ~v0 ~v1 v2 ~v3 = du_U_2268 v2
du_U_2268 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
du_U_2268 v0 = coe v0
-- Once.LinCore.VCode.Sim.Owed.Function.GV._.blocks-all
d_blocks'45'all_2270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_blocks'45'all_2270 v0 ~v1 v2 v3 v4 v5 v6 ~v7
  = du_blocks'45'all_2270 v0 v2 v3 v4 v5 v6
du_blocks'45'all_2270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_blocks'45'all_2270 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'all_6980
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Sim.Owed.Function.GV._.funsOf
d_funsOf_2274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_funsOf_2274 v0 ~v1 v2 v3 v4 v5 v6 ~v7
  = du_funsOf_2274 v0 v2 v3 v4 v5 v6
du_funsOf_2274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_funsOf_2274 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_funsOf_15156
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Sim.Owed.Function.GV._.vprog
d_vprog_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_vprog_2276 v0 ~v1 v2 v3 v4 v5 v6 ~v7
  = du_vprog_2276 v0 v2 v3 v4 v5 v6
du_vprog_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_vprog_2276 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_15224
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Sim.Owed.Function.GV.prog≡
d_prog'8801'_2278 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_prog'8801'_2278 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F._.U
d_U_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
d_U_2302 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_U_2302 v0 v2 v4 v5 v6
du_U_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098
du_U_2302 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
      (coe v1) (coe v2) (coe v3)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)
-- Once.LinCore.VCode.Sim.Owed.Function.F._.blocks-all
d_blocks'45'all_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_blocks'45'all_2304 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_blocks'45'all_2304 v0 v2 v4 v5 v6
du_blocks'45'all_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_blocks'45'all_2304 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'all_6980
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.blocks-in
d_blocks'45'in_2306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
d_blocks'45'in_2306 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_blocks'45'in_2306 v0 v2 v4 v5 v6
du_blocks'45'in_2306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
du_blocks'45'in_2306 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6984
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.ncty
d_ncty_2308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_2308 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_ncty_2308 v0 v2 v4 v5 v6
du_ncty_2308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_2308 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.accFn₀
d_accFn'8320'_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accFn'8320'_2312 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_accFn'8320'_2312 v0 v2 v4 v5 v6
du_accFn'8320'_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_accFn'8320'_2312 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_5016
      (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.accNamed
d_accNamed_2314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accNamed_2314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_accNamed_2314
du_accNamed_2314 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_accNamed_2314
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_accNamed_11948
-- Once.LinCore.VCode.Sim.Owed.Function.F._.blockFun
d_blockFun_2316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_blockFun_2316 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_blockFun_2316 v0 v2 v4 v5 v6
du_blockFun_2316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_blockFun_2316 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_13154
      (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.lowBlock
d_lowBlock_2318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lowBlock_2318 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_lowBlock_2318 v0 v2 v4 v5 v6
du_lowBlock_2318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_lowBlock_2318 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lowBlock_6732
      (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.lookupA
d_lookupA_2324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
d_lookupA_2324 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_lookupA_2324
du_lookupA_2324 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
du_lookupA_2324 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_lookupA_6590 v0 v1 v3
-- Once.LinCore.VCode.Sim.Owed.Function.F._.funsOf
d_funsOf_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_funsOf_2328 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_funsOf_2328 v0 v2 v4 v5 v6
du_funsOf_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_funsOf_2328 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_funsOf_15156
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.vprog
d_vprog_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_vprog_2332 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_vprog_2332 v0 v2 v4 v5 v6
du_vprog_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_vprog_2332 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_15224
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Owed.Function.F._.rootFun
d_rootFun_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_St_2272 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_Root_5910 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_rootFun_2354 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_rootFun_2354 v0 v2 v4 v5 v6
du_rootFun_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_St_2272 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_Root_5910 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_rootFun_2354 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_rootFun_5930
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) v6
-- Once.LinCore.VCode.Sim.Owed.Function.F.blocks-in≡
d_blocks'45'in'8801'_2362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blocks'45'in'8801'_2362 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.root≡
d_root'8801'_2372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_root'8801'_2372 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.Prog
d_Prog_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_Prog_2376 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9
  = du_Prog_2376 v0 v2 v4 v5 v6
du_Prog_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_Prog_2376 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_funsOf_15156
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3420
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'all_6980
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Sim.Owed.Function.F.Prog≡vprog
d_Prog'8801'vprog_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_Prog'8801'vprog_2378 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.Prog-at
d_Prog'45'at_2384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_Prog'45'at_2384 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-prog
d_find'45'prog_2410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'prog_2410 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.o-fn-proof
d_o'45'fn'45'proof_2420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  (MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_SumKey_296 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_o'45'fn'45'proof_2420 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-fold
d_find'45'fold_2448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'fold_2448 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-accP
d_find'45'accP_2468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'accP_2468 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-lent
d_find'45'lent_2494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'lent_2494 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-rec
d_find'45'rec_2528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'rec_2528 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-recB
d_find'45'recB_2568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'recB_2568 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-moreB
d_find'45'moreB_2610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'moreB_2610 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F._.∧-l
d_'8743''45'l_2644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_2644 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-map
d_find'45'map_2666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2612 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'map_2666 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-mapB
d_find'45'mapB_2706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB.T_CovMB_2368 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'mapB_2706 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F.find-more
d_find'45'more_2748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'more_2748 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F._.∧-l
d_'8743''45'l_2780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_2780 = erased
-- Once.LinCore.VCode.Sim.Owed.Function.F._.Root
d_Root_22293 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
