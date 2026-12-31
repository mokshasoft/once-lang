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

module MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Sim.Base.WhichCall._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Defs
d_Defs_28 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.LF∙
d_LF'8729'_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_32 ~v0 ~v1 ~v2 = du_LF'8729'_32
du_LF'8729'_32 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_32
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Sig
d_Sig_38 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Tm
d_Tm_42 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.lentOn
d_lentOn_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_46 ~v0 ~v1 ~v2 = du_lentOn_46
du_lentOn_46 :: Bool
du_lentOn_46
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Sim.Base.WhichCall._.shapeF
d_shapeF_48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_48 ~v0 ~v1 ~v2 = du_shapeF_48
du_shapeF_48 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_48
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Sig.info
d_info_60 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_60 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Sig.sA
d_sA_62 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_62 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Sig.sB
d_sB_64 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_64 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.MonoidFold
d_MonoidFold_152 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.monoidFold?
d_monoidFold'63'_158 ::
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
d_monoidFold'63'_158 v0 ~v1 ~v2 = du_monoidFold'63'_158 v0
du_monoidFold'63'_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_monoidFold'63'_158 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BSig
d_BSig_168 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Key
d_Key_172 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BSig.cod
d_cod_200 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_200 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BSig.dom
d_dom_202 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_202 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BSig.top
d_top_204 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_204 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BLIST
d_BLIST_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_BLIST_234 ~v0 ~v1 ~v2 = du_BLIST_234
du_BLIST_234 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_BLIST_234
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BLIST_1054
-- Once.LinCore.VCode.Sim.Base.WhichCall._.BOOL
d_BOOL_236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_BOOL_236 ~v0 ~v1 ~v2 = du_BOOL_236
du_BOOL_236 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_BOOL_236
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BOOL_1056
-- Once.LinCore.VCode.Sim.Base.WhichCall._.LIST
d_LIST_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_238 ~v0 ~v1 ~v2 = du_LIST_238
du_LIST_238 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_238
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Sim.Base.WhichCall._.NAT
d_NAT_240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_240 ~v0 ~v1 ~v2 = du_NAT_240
du_NAT_240 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_240
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.VCode.Sim.Base.WhichCall._.lentRead
d_lentRead_256 ::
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
d_lentRead_256 v0 ~v1 ~v2 = du_lentRead_256 v0
du_lentRead_256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_lentRead_256 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.d_lentRead_936
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.genOf
d_genOf_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
d_genOf_262 ~v0 ~v1 ~v2 = du_genOf_262
du_genOf_262 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
du_genOf_262
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genOf_2746
-- Once.LinCore.VCode.Sim.Base.WhichCall._.listOf
d_listOf_264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_listOf_264 v0 ~v1 ~v2 = du_listOf_264 v0
du_listOf_264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_listOf_264 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOf_2924
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.listOn
d_listOn_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_listOn_266 v0 ~v1 ~v2 = du_listOn_266 v0
du_listOn_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_listOn_266 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.recOn
d_recOn_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_recOn_268 v0 ~v1 ~v2 = du_recOn_268 v0
du_recOn_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_recOn_268 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2750
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.treeOf
d_treeOf_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_treeOf_270 ~v0 ~v1 ~v2 = du_treeOf_270
du_treeOf_270 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_treeOf_270
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
-- Once.LinCore.VCode.Sim.Base.WhichCall._.verdictOf
d_verdictOf_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
d_verdictOf_272 v0 ~v1 ~v2 = du_verdictOf_272 v0
du_verdictOf_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
du_verdictOf_272 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2712
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall._.walkOn
d_walkOn_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_walkOn_274 v0 ~v1 ~v2 = du_walkOn_274 v0
du_walkOn_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_walkOn_274 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2830
      (coe v0)
-- Once.LinCore.VCode.Sim.Base.WhichCall.SumKey
d_SumKey_296 a0 a1 a2 a3 a4 = ()
data T_SumKey_296
  = C_sk_318 Integer
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool |
    C_ck_334 Bool Bool |
    C_sn_354 Integer
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool |
    C_lk_372 Bool Bool |
    C_lo_396 Integer
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool |
    C_ln_418 Integer
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool
-- Once.LinCore.VCode.Sim.Base.WhichCall.NotSum
d_NotSum_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NotSum_422 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.just≢nothing
d_just'8802'nothing_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_just'8802'nothing_430 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.t≢f
d_t'8802'f_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_432 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.fold?
d_fold'63'_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_fold'63'_450 v0 ~v1 ~v2 v3 v4 v5 v6 v7 ~v8 v9 v10 ~v11
  = du_fold'63'_450 v0 v3 v4 v5 v6 v7 v9 v10
du_fold'63'_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_fold'63'_450 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v9 v10 v11 v12
               -> let v13
                        = coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
                            (coe v0) (coe v1) (coe v4) (coe v5) (coe v2) (coe v3) (coe v6) in
                  coe
                    (case coe v13 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_monoid'45'inv_1178 v20
                         -> coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe C_sk_318 v9 v10 v11 v12)
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_monoid'45'nat_1198
                         -> coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe C_sn_354 v9 v10 v11 v12)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mcase_858 v9 v10
               -> let v11
                        = coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
                            (coe v0) (coe v1) (coe v4) (coe v5) (coe v2) (coe v3) (coe v6) in
                  coe
                    (coe
                       seq (coe v11)
                       (coe
                          MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_ck_334 v9 v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.lfold?
d_lfold'63'_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_lfold'63'_518 v0 ~v1 ~v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 ~v12
  = du_lfold'63'_518 v0 v3 v4 v5 v6 v7 v10 v11
du_lfold'63'_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_lfold'63'_518 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> let v9
                 = coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion.du_lentRead'45'inv_1064
                     (coe v0) (coe v1) (coe v4) (coe v5) (coe v2) (coe v3) (coe v6) in
           coe
             (case coe v9 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion.C_lent'45'case_906
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mcase_858 v15 v16
                         -> coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_lk_372 v15 v16)
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion.C_lent'45'op_920 v17
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v18 v19 v20 v21
                         -> coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe C_lo_396 v18 v19 v20 v21)
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion.C_lent'45'nat_932
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v17 v18 v19 v20
                         -> coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe C_ln_418 v17 v18 v19 v20)
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.sum?
d_sum'63'_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_sum'63'_556 v0 ~v1 ~v2 v3 v4 = du_sum'63'_556 v0 v3 v4
du_sum'63'_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_sum'63'_556 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbody1_1066 v3 v4 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbodyω_1080 v3 v4 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v3 v4 v5 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v10 v11 v12
               -> case coe v10 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                             -> coe
                                  du_fold'63'_450 (coe v0) (coe v3) (coe v5) (coe v14) (coe v13)
                                  (coe v12) (coe v9)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
                                     (coe v0) (coe v3) (coe v13) (coe v12) (coe v5) (coe v14)
                                     (coe v9))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v3 v4 v5 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v11 v12 v13
               -> case coe v11 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                      -> case coe v14 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v17
                                    -> coe
                                         du_lfold'63'_518 (coe v0) (coe v3) (coe v5) (coe v17)
                                         (coe v16) (coe v13) (coe v10)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.d_lentRead_936
                                            (coe v0) (coe v3)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe v17) (coe v15))
                                               (coe v16))
                                            (coe v13) (coe v5) (coe v17) (coe v10))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kobs_1112 v3 v4 v5
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktr1_1134 v3 v5 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrω_1148 v3 v5 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktro_1156 v3 v4 v6
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrc_1162 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrf_1168 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.ArmKey
d_ArmKey_574 a0 a1 a2 a3 a4 = ()
data T_ArmKey_574
  = C_store'45'key_582 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 |
    C_rec'45'key_588 |
    C_tree'45'key_594 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_lfree'45'key_598 |
    C_copy'45'key_604 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_list'45'key_610 | C_walk'45'key_616
-- Once.LinCore.VCode.Sim.Base.WhichCall.NonRec
d_NonRec_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  T_ArmKey_574 -> ()
d_NonRec_622 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.NotArm
d_NotArm_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NotArm_626 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.NoFold
d_NoFold_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NoFold_632 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.verdict?
d_verdict'63'_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Maybe
     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
    MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
    MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
   T_ArmKey_574 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_verdict'63'_648 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_verdict'63'_648 v5 v6 v7 v8 v9
du_verdict'63'_648 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Maybe
     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
    MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
    MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
   T_ArmKey_574 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_verdict'63'_648 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_forward'45'monoid_856 v6
               -> if coe v2
                    then coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_rec'45'key_588)
                    else coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v4 v0 v1 v3 erased)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_general_858 v6
               -> if coe v2
                    then coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_rec'45'key_588)
                    else coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v4 v0 v1 v3 erased)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_store'45'map_860 v6
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe C_store'45'key_582 v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> if coe v2
             then coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_rec'45'key_588)
             else coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v4 v0 v1 v3 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.list?
d_list'63'_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_list'63'_722 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 = du_list'63'_722 v5
du_list'63'_722 :: Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_list'63'_722 v0
  = if coe v0
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_lfree'45'key_598)
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.tree?
d_tree'63'_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_tree'63'_746 v0 ~v1 ~v2 v3 v4 ~v5 = du_tree'63'_746 v0 v3 v4
du_tree'63'_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_tree'63'_746 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe C_tree'45'key_594 v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_list'63'_722
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOf_2924
                (coe v0) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall._.Verdict
d_Verdict_749 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Base.WhichCall.treeC?
d_treeC'63'_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_treeC'63'_762 ~v0 ~v1 ~v2 ~v3 v4 ~v5 = du_treeC'63'_762 v4
du_treeC'63'_762 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_treeC'63'_762 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe C_copy'45'key_604 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.copy?
d_copy'63'_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_copy'63'_780 ~v0 ~v1 ~v2 v3 = du_copy'63'_780 v3
du_copy'63'_780 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_copy'63'_780 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe
             du_treeC'63'_762
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
                (coe v1))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.free?
d_free'63'_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_free'63'_826 v0 ~v1 ~v2 v3 = du_free'63'_826 v0 v3
du_free'63'_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_free'63'_826 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v2 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v2 v3 v4 v5
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
        -> coe
             du_tree'63'_746 (coe v0) (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
                (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.rec-off
d_rec'45'off_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  (T_ArmKey_574 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'off_874 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall._.by
d_by_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  (T_ArmKey_574 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_886 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.arm?
d_arm'63'_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_arm'63'_896 v0 ~v1 ~v2 v3 v4 = du_arm'63'_896 v0 v3 v4
du_arm'63'_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_arm'63'_896 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbody1_1066 v3 v4 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbodyω_1080 v3 v4 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v3 v4 v5 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v10 v11 v12
               -> case coe v10 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                             -> coe
                                  du_walked_912 (coe v0) (coe v3) (coe v4) (coe v5) (coe v14)
                                  (coe v13) (coe v12) (coe v9)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2830
                                     (coe v0) (coe v1)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v3 v4
                                        v5 v9))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v3 v4 v5 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v11 v12 v13
               -> case coe v11 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                      -> case coe v14 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v17
                                    -> coe
                                         du_walked_962 (coe v0) (coe v3) (coe v4) (coe v5) (coe v17)
                                         (coe v16) (coe v13) (coe v10)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2830
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                               (coe v11)
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe v13))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                               v3 v4 v5 v10))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kobs_1112 v3 v4 v5
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> coe du_copy'63'_780 (coe v7)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
               -> coe du_free'63'_826 (coe v0) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktr1_1134 v3 v5 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrω_1148 v3 v5 v8 v9 v10
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktro_1156 v3 v4 v6
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrc_1162 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrf_1168 v3
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall._.walked
d_walked_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_walked_912 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11
  = du_walked_912 v0 v3 v4 v5 v6 v7 v8 v9 v10
du_walked_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_walked_912 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v8
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_walk'45'key_616)
      else coe
             du_listed_916 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                   (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v1 v2 v3 v7))
-- Once.LinCore.VCode.Sim.Base.WhichCall._.listed
d_listed_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_listed_916 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12
  = du_listed_916 v0 v3 v4 v5 v6 v7 v8 v9 v10
du_listed_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_listed_916 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v8
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_list'45'key_610)
      else coe
             du_verdict'63'_648
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2712
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                   (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v1 v2 v3 v7))
             erased
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2750
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                   (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v1 v2 v3 v7))
             erased erased
-- Once.LinCore.VCode.Sim.Base.WhichCall._.walked
d_walked_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_walked_962 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12
  = du_walked_962 v0 v3 v4 v5 v6 v7 v8 v10 v11
du_walked_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_walked_962 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v8
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_walk'45'key_616)
      else coe
             du_listed_966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                         (coe v5)))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v1 v2 v3 v7))
-- Once.LinCore.VCode.Sim.Base.WhichCall._.listed
d_listed_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_listed_966 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 ~v13
  = du_listed_966 v0 v3 v4 v5 v6 v7 v8 v10 v11
du_listed_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_listed_966 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v8
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_list'45'key_610)
      else coe
             du_verdict'63'_648
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2712
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                         (coe v5)))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v1 v2 v3 v7))
             erased
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2750
                (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v4))
                         (coe v5)))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v1 v2 v3 v7))
             erased erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.∧-l
d_'8743''45'l_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_1020 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.gen-store
d_gen'45'store_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_gen'45'store_1028 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.store-rec
d_store'45'rec_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_store'45'rec_1036 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.∧-r
d_'8743''45'r_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_1070 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.jn
d_jn_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_jn_1078 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.list-rec
d_list'45'rec_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_list'45'rec_1084 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.walk-rec
d_walk'45'rec_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_walk'45'rec_1136 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.nonrec-rec
d_nonrec'45'rec_1190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  T_ArmKey_574 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nonrec'45'rec_1190 = erased
-- Once.LinCore.VCode.Sim.Base.WhichCall.LFree
d_LFree_1216 a0 a1 a2 a3 a4 = ()
data T_LFree_1216 = C_lf_1220
-- Once.LinCore.VCode.Sim.Base.WhichCall.lfreeF?
d_lfreeF'63'_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_lfreeF'63'_1228 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 ~v7
  = du_lfreeF'63'_1228 v4 v6
du_lfreeF'63'_1228 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Bool -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_lfreeF'63'_1228 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> if coe v1
             then coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe v1)
                    (coe
                       MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                       (coe C_lf_1220))
             else coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe v1) (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.lfreeT?
d_lfreeT'63'_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_lfreeT'63'_1266 v0 ~v1 ~v2 v3 = du_lfreeT'63'_1266 v0 v3
du_lfreeT'63'_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_lfreeT'63'_1266 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
        -> coe
             du_lfreeF'63'_1228
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
                (coe v2))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOf_2924
                (coe v0) (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.lfree?
d_lfree'63'_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_lfree'63'_1298 v0 ~v1 ~v2 v3 v4 = du_lfree'63'_1298 v0 v3 v4
du_lfree'63'_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_lfree'63'_1298 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbody1_1066 v3 v4 v8 v9 v10
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbodyω_1080 v3 v4 v8 v9 v10
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v3 v4 v5 v9
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v3 v4 v5 v10
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kobs_1112 v3 v4 v5
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
               -> coe du_lfreeT'63'_1266 (coe v0) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktr1_1134 v3 v5 v8 v9 v10
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrω_1148 v3 v5 v8 v9 v10
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktro_1156 v3 v4 v6
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrc_1162 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrf_1168 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Base.WhichCall.nonrec-lf
d_nonrec'45'lf_1308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  T_ArmKey_574 ->
  AgdaAny ->
  T_LFree_1216 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nonrec'45'lf_1308 = erased
