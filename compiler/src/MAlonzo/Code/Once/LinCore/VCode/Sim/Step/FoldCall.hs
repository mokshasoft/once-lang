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

module MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Table
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.HoldsImage
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Run
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Answer
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Relation
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Words
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Sim.Step.FoldCall._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LF∙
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
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LTm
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
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig
d_Sig_30 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Tm
d_Tm_34 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.info
d_info_46 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_46 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.sA
d_sA_48 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_48 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.sB
d_sB_50 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_50 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.monoidFold?
d_monoidFold'63'_140 ::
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
d_monoidFold'63'_140 v0 ~v1 ~v2 = du_monoidFold'63'_140 v0
du_monoidFold'63'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_monoidFold'63'_140 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.GenAt
d_GenAt_144 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LIST
d_LIST_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_146 ~v0 ~v1 ~v2 = du_LIST_146
du_LIST_146 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_146
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Sim.Step.FoldCall._.NAT
d_NAT_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_148 ~v0 ~v1 ~v2 = du_NAT_148
du_NAT_148 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_148
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig
d_BSig_166 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Codeᴵ
d_Code'7477'_172 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Insᴵ
d_Ins'7477'_174 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Key
d_Key_178 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.cod
d_cod_380 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_380 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.dom
d_dom_382 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_382 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.top
d_top_384 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_384 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.MonoidFold
d_MonoidFold_421 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Ret
d_Ret_524 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Slots
d_Slots_542 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Stk
d_Stk_544 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.allK
d_allK_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_582 ~v0 ~v1 ~v2 = du_allK_582
du_allK_582 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_582
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
-- Once.LinCore.VCode.Sim.Step.FoldCall._.univ
d_univ_722 ::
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
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_univ_722 v0 ~v1 v2 = du_univ_722 v0 v2
du_univ_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
du_univ_722 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.ProgramW.ncty
d_ncty_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_1004 v0 ~v1 v2 = du_ncty_1004 v0 v2
du_ncty_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_1004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Id
d_Id_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_1040 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.MV
d_MV_1042 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.wsz
d_wsz_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_1056 ~v0 ~v1 ~v2 = du_wsz_1056
du_wsz_1056 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_1056 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Sim.Step.FoldCall._.cnt
d_cnt_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_cnt_1080 ~v0 ~v1 ~v2 = du_cnt_1080
du_cnt_1080 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_cnt_1080
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH
d_InvH_1084 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-above
d_i'45'above_1090 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'above_1090 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-exact
d_i'45'exact_1092 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'exact_1092 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-le1
d_i'45'le1_1094 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_i'45'le1_1094 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-sees
d_i'45'sees_1096 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'sees_1096 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'sees_2748
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-seesR
d_i'45'seesR_1098 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'seesR_1098 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'seesR_2750
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-ser
d_i'45'ser_1100 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'ser_1100 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Rel.W
d_W_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_W_1120 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun
d_VFun_1174 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState
d_VState_1186 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.findFn
d_findFn_1200 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_1200 ~v0 ~v1 ~v2 = du_findFn_1200
du_findFn_1200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_1200 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022 v5 v6
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.stepsS
d_stepsS_1210 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepsS_1210 ~v0 ~v1 ~v2 = du_stepsS_1210
du_stepsS_1210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepsS_1210 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1286 v0 v2 v3 v4
      v5 v6 v7
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.blocks
d_blocks_1232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.code
d_code_1234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_1234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.env
d_env_1236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.frame
d_frame_1238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_1238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.stack
d_stack_1240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_1240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.vmem
d_vmem_1242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_1242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem
d_Mem_1250 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.gets
d_gets_1268 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_1268 ~v0 ~v1 ~v2 = du_gets_1268
du_gets_1268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_1268 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.outOf
d_outOf_1286 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_1286 ~v0 ~v1 ~v2 = du_outOf_1286
du_outOf_1286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_1286 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_outOf_384 v4
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.run
d_run_1302 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_1302 ~v0 ~v1 ~v2 = du_run_1302
du_run_1302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_1302 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 v0 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.sets
d_sets_1306 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_1306 ~v0 ~v1 ~v2 = du_sets_1306
du_sets_1306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_1306 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_sets_306 v2 v4 v5 v6
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem.alloc
d_alloc_1336 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_1336 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem.loc
d_loc_1338 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_1338 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.blocks
d_blocks_1342 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1342 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.entry
d_entry_1344 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_1344 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.frame
d_frame_1346 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_1346 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.name
d_name_1348 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_1348 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.params
d_params_1350 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_1350 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.retw
d_retw_1352 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_1352 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.muLay
d_muLay_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2484
d_muLay_1418 ~v0 ~v1 ~v2 = du_muLay_1418
du_muLay_1418 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2484
du_muLay_1418
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Lowering.monoidFoldFun
d_monoidFoldFun_1686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_1686 ~v0 ~v1 ~v2 = du_monoidFoldFun_1686
du_monoidFoldFun_1686 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_1686 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5730
      v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sh
d_Sh_1869 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Cfg
d_Cfg_1871 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.idx
d_idx_2848 ::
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
d_idx_2848 ~v0 ~v1 ~v2 = du_idx_2848
du_idx_2848 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_idx_2848 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Lower.du_idx_844 v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall._.nameOf
d_nameOf_2850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_2850 ~v0 ~v1 ~v2 = du_nameOf_2850
du_nameOf_2850 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_2850 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814
-- Once.LinCore.VCode.Sim.Step.FoldCall._.FoldR
d_FoldR_2854 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.elems
d_elems_2856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
d_elems_2856 ~v0 ~v1 ~v2 = du_elems_2856
du_elems_2856 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
du_elems_2856 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_elems_1044
      v1
-- Once.LinCore.VCode.Sim.Step.FoldCall._.genV
d_genV_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> Integer
d_genV_2858 v0 ~v1 ~v2 = du_genV_2858 v0
du_genV_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> Integer
du_genV_2858 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_genV_1072
      (coe v0) v1 v3 v4
-- Once.LinCore.VCode.Sim.Step.FoldCall._.nels
d_nels_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
d_nels_2860 v0 ~v1 ~v2 = du_nels_2860 v0
du_nels_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
du_nels_2860 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.IL
d_IL_2874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_IL_2874 ~v0 ~v1 ~v2 = du_IL_2874
du_IL_2874 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_IL_2874
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_IL_1504
-- Once.LinCore.VCode.Sim.Step.FoldCall._.ids
d_ids_2876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_ids_2876 ~v0 ~v1 ~v2 = du_ids_2876
du_ids_2876 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_ids_2876 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510 v1
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Inj
d_Inj_2882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Inj_2882 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.isOp
d_isOp_2886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isOp_2886 ~v0 ~v1 ~v2 = du_isOp_2886
du_isOp_2886 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isOp_2886 v0
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Table.du_isOp_42
-- Once.LinCore.VCode.Sim.Step.FoldCall.fold-bits
d_fold'45'bits_2900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fold'45'bits_2900 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.U
d_U_2956 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_U_2956 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_U_2956 v0 v2 v4 v5 v6
du_U_2956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
du_U_2956 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1) (coe v2) (coe v3)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.ncty
d_ncty_2960 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_2960 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_ncty_2960 v0 v2 v4 v5 v6
du_ncty_2960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_2960 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.monoidFoldFun
d_monoidFoldFun_2964 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_2964 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                     ~v11
  = du_monoidFoldFun_2964
du_monoidFoldFun_2964 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_2964
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5730
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep
d_FrameKeep_2968 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.T₀
d_T'8320'_2972 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_T'8320'_2972 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_T'8320'_2972
du_T'8320'_2972 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
du_T'8320'_2972
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_5052
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated
d_VRelated_2974 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
                a15 a16 a17 a18
  = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-frame
d_k'45'frame_2986 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'frame_2986 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-free
d_k'45'free_2988 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'free_2988 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-next
d_k'45'next_2990 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'45'next_2990 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_k'45'next_5338
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-saved
d_k'45'saved_2992 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'saved_2992 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-slots
d_k'45'slots_2994 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'slots_2994 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-stack
d_k'45'stack_2996 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5310 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'stack_2996 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-here
d_v'45'here_3000 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  AgdaAny
d_v'45'here_3000 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'here_5500
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-kr
d_v'45'kr_3002 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_KR_5100
d_v'45'kr_3002 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'kr_5502
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-pt
d_v'45'pt_3004 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VPnt_5012
d_v'45'pt_3004 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'pt_5498
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-run
d_v'45'run_3006 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_v'45'run_3006 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-θ
d_v'45'θ_3008 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_v'45'θ_3008 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_5496 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.W
d_W_3012 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  ()
d_W_3012 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem
d_Mem_3018 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gets
d_gets_3022 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_3022 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_gets_3022
du_gets_3022 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_3022
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.outOf
d_outOf_3024 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_3024 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_outOf_3024
du_outOf_3024 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_3024
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_outOf_384
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.run
d_run_3026 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_3026 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_run_3026 v3
du_run_3026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_3026 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.sets
d_sets_3030 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_3030 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_sets_3030
du_sets_3030 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_3030
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_sets_306
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem.alloc
d_alloc_3034 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_3034 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem.loc
d_loc_3036 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_3036 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState
d_VState_3040 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.findFn
d_findFn_3044 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_3044 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_findFn_3044
du_findFn_3044 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_3044
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.stepsS
d_stepsS_3046 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepsS_3046 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
  = du_stepsS_3046 v3 v7 v8
du_stepsS_3046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepsS_3046 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1286 (coe v0)
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v1)
      (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.blocks
d_blocks_3052 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_3052 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.code
d_code_3054 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_3054 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.env
d_env_3056 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_3056 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.frame
d_frame_3058 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_3058 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.stack
d_stack_3060 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_3060 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.vmem
d_vmem_3062 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_3062 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegAns.RegX
d_RegX_3074 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()
d_RegX_3074 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegAns.rAns
d_rAns_3076 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rAns_3076 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_rAns_3076 v3
du_rAns_3076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rAns_3076 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop.du_rAns_412
      (coe v0) v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegX
d_RegX_3100 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()
d_RegX_3100 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.rAns
d_rAns_3102 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rAns_3102 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_rAns_3102 v3
du_rAns_3102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rAns_3102 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop.du_rAns_412
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.bitsF
d_bitsF_3106 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer
d_bitsF_3106 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_bitsF_3106 v3
du_bitsF_3106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> Integer
du_bitsF_3106 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.fromℤ
d_fromℤ_3110 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer -> Integer
d_fromℤ_3110 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_fromℤ_3110 v3
du_fromℤ_3110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer
du_fromℤ_3110 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells
d_Cells_3114 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed
d_Freed_3118 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept
d_Kept_3122 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.LSegG
d_LSegG_3126 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> ()
d_LSegG_3126 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.argsOf
d_argsOf_3128 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () -> Bool -> AgdaAny -> AgdaAny -> [AgdaAny]
d_argsOf_3128 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_argsOf_3128
du_argsOf_3128 :: () -> Bool -> AgdaAny -> AgdaAny -> [AgdaAny]
du_argsOf_3128 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_argsOf_2546 v1
      v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.genW
d_genW_3130 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_genW_3130 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_genW_3130
du_genW_3130 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_genW_3130
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_genW_2712
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-below
d_c'45'below_3136 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'below_3136 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'below_3780
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-live
d_c'45'live_3138 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'live_3138 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'live_3772
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-pos
d_c'45'pos_3140 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_c'45'pos_3140 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'pos_3774
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-uniq
d_c'45'uniq_3142 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_c'45'uniq_3142 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'uniq_3776
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-M
d_f'45'M_3146 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  Integer -> Bool
d_f'45'M_3146 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_f'45'M_3832
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-M-miss
d_f'45'M'45'miss_3148 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'M'45'miss_3148 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-al
d_f'45'al_3150 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'al_3150 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-hit
d_f'45'hit_3152 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hit_3152 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-hlt
d_f'45'hlt_3154 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hlt_3154 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-log
d_f'45'log_3156 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'log_3156 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-miss
d_f'45'miss_3158 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'miss_3158 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-al
d_k'45'al_3162 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'al_3162 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-flt
d_k'45'flt_3164 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'flt_3164 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-heap
d_k'45'heap_3166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'heap_3166 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-hlt
d_k'45'hlt_3168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'hlt_3168 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-lft
d_k'45'lft_3170 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'lft_3170 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-log
d_k'45'log_3172 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'log_3172 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads
d_heads_3180 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_heads_3180 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_heads_3180 v9
du_heads_3180 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_heads_3180 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.litOf
d_litOf_3194 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litOf_3194 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_litOf_3194
du_litOf_3194 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_litOf_3194
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_litOf_2492
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Call.Answer
d_Answer_3198 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Sum.Base.T__'8846'__30) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586) ->
  (Integer -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_Answer_3198 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_Answer_3198 v3
du_Answer_3198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Sum.Base.T__'8846'__30) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586) ->
  (Integer -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_Answer_3198 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18 v19 v20 v21 v22 v23
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_Answer_3454
      (coe v0) v1 v2 v4 v10 v15 v23
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.lit
d_lit_3204 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_lit_3204 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_lit_3204
du_lit_3204 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_lit_3204
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Answer.du_lit_878
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VV
d_VV_3278 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.place
d_place_3280 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_place_3280 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_place_3280
du_place_3280 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_place_3280
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Tr
d_Tr_3326 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()
d_Tr_3326 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.IntW
d_IntW_3328 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_IntW_3328 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.rint
d_rint_3340 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rint_3340 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13 v14 ~v15 ~v16 ~v17 v18 v19
  = du_rint_3340 v3 v14 v18 v19
du_rint_3340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rint_3340 v0 v1 v2 v3
  = if coe v1
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_op'45'int_198
             (coe v0) (coe v2) (coe v3)
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_op'45'int_198
             (coe v0) (coe v3) (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch
d_MonoidArch_3370 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_MonoidArch_3370
  = C_constructor_3476 (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
                        Bool ->
                        Integer ->
                        MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
                        MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                       (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
                        AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.rx
d_rx_3432 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx_3432 v0
  = case coe v0 of
      C_constructor_3476 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.litW
d_litW_3436 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litW_3436 v0
  = case coe v0 of
      C_constructor_3476 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-out
d_lit'45'out_3444 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'out_3444 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-kept
d_lit'45'kept_3452 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586
d_lit'45'kept_3452 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-int
d_lit'45'int_3456 ::
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'int_3456 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.w-int
d_w'45'int_3460 ::
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'int_3460 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.bits
d_bits_3462 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits_3462 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.ilit
d_ilit_3466 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ilit_3466 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            v13
  = du_ilit_3466 v3 v13
du_ilit_3466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ilit_3466 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0))
         (coe v1))
      erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.iw
d_iw_3472 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_iw_3472 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13
  = du_iw_3472 v13
du_iw_3472 :: Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_iw_3472 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.serials-place
d_serials'45'place_3482 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_serials'45'place_3482 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.ids-all
d_ids'45'all_3500 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ids'45'all_3500 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  v12 v13
  = du_ids'45'all_3500 v12 v13
du_ids'45'all_3500 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ids'45'all_3500 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
         (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids'45'cnt_1920
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.bits
d_bits_3514 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits_3514 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ilit
d_ilit_3516 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ilit_3516 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_ilit_3516 v3
du_ilit_3516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ilit_3516 v0 = coe du_ilit_3466 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.iw
d_iw_3518 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_iw_3518 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_iw_3518
du_iw_3518 :: Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_iw_3518 = coe du_iw_3472
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-int
d_lit'45'int_3520 ::
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'int_3520 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-kept
d_lit'45'kept_3522 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2586
d_lit'45'kept_3522 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-out
d_lit'45'out_3524 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'out_3524 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.litW
d_litW_3526 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litW_3526 v0 = coe d_litW_3436 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rx
d_rx_3528 ::
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx_3528 v0 = coe d_rx_3432 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.w-int
d_w'45'int_3530 ::
  T_MonoidArch_3370 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'int_3530 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gen-int
d_gen'45'int_3538 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_gen'45'int_3538 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 v13 ~v14 v15 v16
  = du_gen'45'int_3538 v3 v13 v15 v16
du_gen'45'int_3538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_gen'45'int_3538 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'head_980
        -> coe du_iw_3472 (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'lit_986
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v6
               -> coe du_ilit_3466 (coe v0) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gen-lit
d_gen'45'lit_3554 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gen'45'lit_3554 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads-int
d_heads'45'int_3570 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_heads'45'int_3570 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 ~v12 v13 ~v14 v15 v16
  = du_heads'45'int_3570 v3 v13 v15 v16
du_heads'45'int_3570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_heads'45'int_3570 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v5 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v9
               -> coe
                    seq (coe v9)
                    (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v9
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v12 v13
                      -> case coe v12 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v15
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (coe du_gen'45'int_3538 (coe v0) (coe v1) (coe v2) (coe v15))
                                  (coe du_heads'45'int_3570 (coe v0) (coe v1) (coe v2) (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads-lit
d_heads'45'lit_3592 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heads'45'lit_3592 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.srcs-int
d_srcs'45'int_3612 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_srcs'45'int_3612 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                   ~v12 v13 ~v14 v15 v16
  = du_srcs'45'int_3612 v3 v13 v15 v16
du_srcs'45'int_3612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_srcs'45'int_3612 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe du_gen'45'int_3538 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe du_srcs'45'int_3612 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.srcs-lit
d_srcs'45'lit_3630 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_srcs'45'lit_3630 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain
d_OChain_3662 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20 a21 a22 a23
  = ()
data T_OChain_3662
  = C_constructor_3746 MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
                       [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                       [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] AgdaAny
                       MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                       MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                       ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                         MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.xw
d_xw_3716 ::
  T_OChain_3662 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_xw_3716 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.split
d_split_3718 ::
  T_OChain_3662 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_split_3718 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.hs
d_hs_3720 ::
  T_OChain_3662 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_hs_3720 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.nodes
d_nodes_3722 ::
  T_OChain_3662 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodes_3722 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.seg
d_seg_3724 :: T_OChain_3662 -> AgdaAny
d_seg_3724 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.ints
d_ints_3726 ::
  T_OChain_3662 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ints_3726 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.lits
d_lits_3728 ::
  T_OChain_3662 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lits_3728 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.counted
d_counted_3732 ::
  T_OChain_3662 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_counted_3732 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.cells
d_cells_3744 ::
  T_OChain_3662 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750
d_cells_3744 v0
  = case coe v0 of
      C_constructor_3746 v1 v3 v4 v5 v6 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.own-call
d_own'45'call_3818 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_own'45'call_3818 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
                   ~v29 v30 v31 v32 v33 v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42 ~v43
                   ~v44 v45 v46
  = du_own'45'call_3818
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v26 v28 v30 v31 v32 v33 v34 v37 v38 v45 v46
du_own'45'call_3818 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_own'45'call_3818 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
  = let v31
          = coe
              du_CR_4004 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
              (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
              (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
              (coe v19) (coe v20) (coe v21) (coe v22) (coe v23) (coe v24)
              (coe v25) (coe v27) (coe v29) in
    coe
      (case coe v31 of
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v32 v33
           -> case coe v33 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v34 v35
                  -> case coe v35 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v36 v37
                         -> case coe v37 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v38 v39
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v32)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe
                                           du_σ'8242'_4038 (coe v0) (coe v2) (coe v4) (coe v5)
                                           (coe v6) (coe v9) (coe v13) (coe v14) (coe v15) (coe v16)
                                           (coe v17) (coe v18) (coe v19) (coe v20) (coe v21)
                                           (coe v26) (coe v27) (coe v34))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                 (coe
                                                    du_REL_4044 (coe v0) (coe v2) (coe v4) (coe v5)
                                                    (coe v6) (coe v9) (coe v13) (coe v14) (coe v15)
                                                    (coe v16) (coe v17) (coe v18) (coe v19)
                                                    (coe v20) (coe v21) (coe v26) (coe v27)
                                                    (coe v28) (coe v29) (coe v30) (coe v34))
                                                 erased)
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                 (coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_fk_5352
                                                       (coe v21))
                                                    (coe v39))))))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.θ
d_θ_3878 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_θ_3878 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
         ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38
         ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_θ_3878 v37
du_θ_3878 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_θ_3878 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_5496 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.AC
d_AC_3880 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.T_AtCall_3482
d_AC_3880 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_AC_3880 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_AC_3880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.T_AtCall_3482
du_AC_3880 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.du_at'45'call_3664
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.C_ow'45'int_3450)
      (coe v14)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.aE
d_aE_3884 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [Integer]
d_aE_3884 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_aE_3884 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_aE_3884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  [Integer]
du_aE_3884 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_aE_3578
      (coe
         du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.aV
d_aV_3886 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [Integer]
d_aV_3886 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_aV_3886 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_aV_3886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  [Integer]
du_aV_3886 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_aV_3580
      (coe
         du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.g
d_g_3902 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_g_3902 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
         ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
         ~v42 ~v43 ~v44 ~v45 ~v46
  = du_g_3902 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_g_3902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_g_3902 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_g_3572
      (coe
         du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffE′
d_OffE'8242'_3918 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [Integer] -> ()
d_OffE'8242'_3918 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffS′
d_OffS'8242'_3922 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [Integer] -> ()
d_OffS'8242'_3922 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffR′
d_OffR'8242'_3926 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [Integer] -> ()
d_OffR'8242'_3926 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wE
d_wE_3930 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> Integer
d_wE_3930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
          ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38
          ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wE_3930 v16
du_wE_3930 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wE_3930 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wC
d_wC_3932 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> Integer
d_wC_3932 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
          ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38
          ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wC_3932 v15
du_wC_3932 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wC_3932 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
         (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0))))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.F
d_F_3934 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_F_3934 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
         ~v29 v30 v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41 ~v42
         ~v43 ~v44 ~v45 ~v46
  = du_F_3934
      v0 v2 v4 v5 v6 v15 v16 v17 v18 v19 v22 v23 v24 v26 v28 v30 v31 v32
      v33 v37
du_F_3934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_F_3934 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5730
      (coe
         MAlonzo.Code.Once.LinCore.Lower.du_idx_844
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
               (coe v1) (coe v2) (coe v3)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_κ'8712'_3574
            (coe
               du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v19))))
      (coe du_wE_3930 (coe v6)) (coe du_wC_3932 (coe v5))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852
         (coe v15) (coe v16) (coe v17) (coe v18))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rx′
d_rx'8242'_3942 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx'8242'_3942 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 v8 ~v9 ~v10 ~v11 v12
                ~v13 ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27
                v28 ~v29 v30 v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
                ~v42 ~v43 ~v44 ~v45 ~v46 v47 v48 v49 v50 v51 ~v52 ~v53
  = du_rx'8242'_3942
      v0 v2 v4 v5 v6 v8 v12 v15 v16 v17 v18 v19 v22 v23 v24 v26 v28 v30
      v31 v32 v33 v37 v47 v48 v49 v50 v51
du_rx'8242'_3942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_rx'8242'_3942 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
  = coe
      d_rx_3432 v6 erased v19 v20
      (coe
         v5
         (coe
            du_F_3934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
            (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
            (coe v15) (coe v16) (coe v17) (coe v18) (coe v19) (coe v20)
            (coe v21)))
      v22 v23 v24 erased v25 v26 erased erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rint′
d_rint'8242'_3962 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rint'8242'_3962 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24
                  ~v25 ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 v33 ~v34 ~v35 ~v36 ~v37
                  ~v38 ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46 ~v47 ~v48
  = du_rint'8242'_3962 v3 v33
du_rint'8242'_3962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rint'8242'_3962 v0 v1 = coe du_rint_3340 (coe v0) (coe v1)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.fF
d_fF_3968 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fF_3968 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.Answer
d_Answer_3974 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_Answer_3974 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
              ~v26 ~v27 ~v28 ~v29 v30 ~v31 v32 v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39
              ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_Answer_3974 v3 v12 v30 v32 v33
du_Answer_3974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_MonoidArch_3370 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_Answer_3974 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_Answer_3454
      (coe v0) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.du_unitLit_14)
      (coe d_litW_3436 (coe v1)) (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wsE
d_wsE_3978 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_wsE_3978 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
           ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wsE_3978
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_wsE_3978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_wsE_3978 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argE_3588
         (coe
            du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CH
d_CH_3980 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> T_OChain_3662
d_CH_3980 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_CH_3980
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_CH_3980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  T_OChain_3662
du_CH_3980 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      v15
      (MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_5496
         (coe v14))
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v13))))
      (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v13)))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argV_3590
            (coe
               du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
               (coe v13) (coe v14))))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argV_3590
               (coe
                  du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                  (coe v13) (coe v14)))))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.xw
d_xw_3982 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_xw_3982 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_xw_3982
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_xw_3982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_xw_3982 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      d_xw_3716
      (coe
         du_CH_3980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14) (coe v15))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.gA
d_gA_3984 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gA_3984 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.eX′
d_eX'8242'_3988 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eX'8242'_3988 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.eX
d_eX_3994 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eX_3994 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.is
d_is_4000 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_is_4000 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_is_4000
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_is_4000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_is_4000 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612
         (coe du_θ_3878 (coe v14)))
      (coe
         d_nodes_3722
         (coe
            du_CH_3980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v15)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CL
d_CL_4002 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750
d_CL_4002 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 v25 v26 ~v27 v28 v29
          ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42 ~v43
          ~v44 v45 ~v46
  = du_CL_4002
      v0 v2 v4 v5 v6 v15 v16 v17 v18 v19 v22 v23 v24 v25 v26 v28 v29 v37
      v38 v45
du_CL_4002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_3750
du_CL_4002 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19
  = coe
      d_cells_3744
      (coe
         du_CH_3980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)
         (coe v15) (coe v17) (coe v19))
      v16 erased
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned.du_top'45'le_1140
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v5))
         (coe v13))
      (MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736
         (coe v18))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CR
d_CR_4004 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_CR_4004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 ~v14 v15
          v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28 ~v29 v30
          v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41 ~v42 ~v43 ~v44
          v45 ~v46
  = du_CR_4004
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v26 v28 v30 v31 v32 v33 v37 v45
du_CR_4004 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_CR_4004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_callRun_3486
      (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
         (coe v2) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
         (coe v2) (coe v4) (coe v5) (coe v6)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
            (coe v2) (coe v4) (coe v5)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)))
      (coe v9) (coe v7) (coe v8) (coe v10) (coe v24) (coe v25)
      (coe du_wE_3930 (coe v13))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.du_unitLit_14)
      (coe v23)
      (coe
         du_F_3934 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v12)
         (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
         (coe v19) (coe v20) (coe v21) (coe v22) (coe v23) (coe v24)
         (coe v25) (coe v26))
      (\ v28 v29 v30 v31 v32 v33 v34 ->
         coe
           du_rx'8242'_3942 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6)
           (coe v8) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
           (coe v16) (coe v17) (coe v18) (coe v19) (coe v20) (coe v21)
           (coe v22) (coe v23) (coe v24) (coe v25) (coe v26) v28 v29 v30 v31
           v32)
      (\ v28 v29 -> coe du_rint'8242'_3962 (coe v3) (coe v25))
      (coe d_litW_3436 (coe v11)) (coe du_ilit_3466 (coe v3))
      (coe du_wC_3932 (coe v12)) (coe v22)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_cK_3584
         (coe
            du_AC_3880 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v21))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v21))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_c_3582
         (coe
            du_AC_3880 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_wsE_3978 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               du_xw_3982 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
               (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
               (coe v20) (coe v21) (coe v26) (coe v27))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         d_hs_3720
         (coe
            du_CH_3980 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
      (coe
         du_is_4000 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
         (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
         (coe v20) (coe v21) (coe v26) (coe v27))
      (coe
         du_xw_3982 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
         (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
         (coe v20) (coe v21) (coe v26) (coe v27))
      erased
      (coe
         d_ints_3726
         (coe
            du_CH_3980 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
      (coe
         d_seg_3724
         (coe
            du_CH_3980 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.KFREE
d_KFREE_4012 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_KFREE_4012 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.SP
d_SP_4028 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_SP_4028 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OFF
d_OFF_4030 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_OFF_4030 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42
           ~v43 ~v44 v45 ~v46
  = du_OFF_4030
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v38 v45
du_OFF_4030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_OFF_4030 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned.du_off'45'top_1040
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v6))
      (coe v7) (coe v11) (coe v12) (coe v10) (coe v15)
      (coe
         d_nodes_3722
         (coe
            du_CH_3980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v16)))
      (coe
         d_counted_3732
         (coe
            du_CH_3980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v16)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ANS
d_ANS_4036 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ANS_4036 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.σ′
d_σ'8242'_4038 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_σ'8242'_4038 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27
               v28 ~v29 ~v30 ~v31 ~v32 ~v33 v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
               ~v42 ~v43 ~v44 ~v45 ~v46 v47
  = du_σ'8242'_4038
      v0 v2 v4 v5 v6 v9 v16 v17 v18 v19 v22 v23 v24 v26 v28 v34 v37 v47
du_σ'8242'_4038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_σ'8242'_4038 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v14))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v14))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_cK_3584
         (coe
            du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.du_set_296
         (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v14))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_c_3582
            (coe
               du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16)))
         (coe
            v5 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) v15))
      (coe v17)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.REL
d_REL_4044 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470
d_REL_4044 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42
           ~v43 ~v44 v45 v46 v47 ~v48
  = du_REL_4044
      v0 v2 v4 v5 v6 v9 v16 v17 v18 v19 v22 v23 v24 v26 v28 v34 v37 v38
      v45 v46 v47
du_REL_4044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470
du_REL_4044 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_after_3604
      (coe
         du_AC_3880 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
         (coe v14) (coe v16))
      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v15)
      (coe
         v5 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) v15)
      (\ v21 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.C_vbase_1670)
      v20
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3572
         (coe
            du_is_4000 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16) (coe v18)))
      v19 erased
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_OFF_4030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16) (coe v17) (coe v18)))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_OFF_4030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16) (coe v17) (coe v18))))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_OFF_4030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16) (coe v17) (coe v18))))
      erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.REL-θ
d_REL'45'θ_4054 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3662) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_3790 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_REL'45'θ_4054 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.sum-call
d_sum'45'call_4136 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sum'45'call_4136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 v25 v26 ~v27 v28
                   ~v29 v30 v31 v32 v33 v34 v35 v36 ~v37 ~v38 ~v39 ~v40 v41 ~v42
  = du_sum'45'call_4136
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v25 v26 v28 v30 v31 v32 v33 v34 v35 v36 v41
du_sum'45'call_4136 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sum'45'call_4136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
  = coe
      du_own'45'call_3818 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
         (coe v16))
      (coe v12) (coe v13) (coe v14) (coe v15) (coe v17) (coe v18)
      (coe v19) (coe v21) (coe v22) (coe v23) (coe v24) (coe v25)
      (coe v26) (coe v27) (coe v28) (coe v29)
      (\ v31 v32 v33 v34 v35 ->
         coe
           du_ch_4172 (coe v3) (coe v9) (coe v16) (coe v20) (coe v24)
           (coe v30) v31 v35)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ch
d_ch_4172 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3662
d_ch_4172 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 v19 ~v20 ~v21 ~v22 ~v23 ~v24 v25 ~v26 ~v27
          ~v28 ~v29 ~v30 v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 v41
          ~v42 v43 ~v44 ~v45 ~v46 v47
  = du_ch_4172 v3 v9 v19 v25 v31 v41 v43 v47
du_ch_4172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3662
du_ch_4172 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_3746
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'lseg_1722
            (coe v6) (coe v3) (coe v7)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
         (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
         (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_lseg'45'g_2126
         (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
            (coe v1) (coe v2) (coe v3))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612 (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
               (coe v3)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'lseg_1722
                  (coe v6) (coe v3) (coe v7)))))
      (coe du_heads'45'int_3570 (coe v0) (coe v4) (coe v5) (coe v3))
      (coe du_ids'45'all_3500 (coe v2) (coe v3))
      (\ v8 v9 v10 v11 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_cells'45'of_2174
           (coe v2) (coe v3) (coe v10) (coe v7))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.nat-call
d_nat'45'call_4246 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_nat'45'call_4246 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 ~v19 ~v20 v21 v22 v23 v24 v25 ~v26 v27 ~v28
                   v29 v30 v31 v32 v33 v34 v35 ~v36 ~v37 ~v38 ~v39 ~v40
  = du_nat'45'call_4246
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v21 v22 v23
      v24 v25 v27 v29 v30 v31 v32 v33 v34 v35
du_nat'45'call_4246 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_nat'45'call_4246 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28
  = coe
      du_own'45'call_3818 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)
      (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v17)
      (coe v18) (coe v20) (coe v21) (coe v22)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20
         (coe v23))
      (coe v24) (coe v25) (coe v26) (coe v27) (coe v28)
      (\ v29 v30 v31 v32 v33 ->
         coe
           du_ch_4278 (coe v0) (coe v3) (coe v9) (coe v19) (coe v23) v29 v33)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ch
d_ch_4278 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3370 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5470 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3662
d_ch_4278 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 v24 ~v25 ~v26
          ~v27 ~v28 ~v29 v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39
          ~v40 v41 ~v42 ~v43 ~v44 v45
  = du_ch_4278 v0 v3 v9 v24 v30 v41 v45
du_ch_4278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3662
du_ch_4278 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_3746
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'nseg_1770
            (coe v5) (coe v3) (coe v6)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe v2 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
            (coe v0) (coe v4) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids_1522
         (coe v3))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'nseg_1770
               (coe v5) (coe v3) (coe v6))))
      (coe
         du_srcs'45'int_3612 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20
            (coe v4))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'lit_986)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
            (coe v0) (coe v4) (coe v3)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids_1522
            (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids'45'cnt_2230
            (coe v3)))
      (\ v7 v8 v9 v10 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ncells'45'of_2258
           (coe v3) (coe v9) (coe v6))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OneW
d_OneW_34943 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
