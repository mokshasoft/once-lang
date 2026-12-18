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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Emit where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Check
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FrameSize
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Slot
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type

-- Once.LinCore.VCode.Compile.Emit._.Sig
d_Sig_14 a0 = ()
-- Once.LinCore.VCode.Compile.Emit._.Sig.info
d_info_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_22 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.Sig.sA
d_sA_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_24 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.Sig.sB
d_sB_26 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_26 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VBlock
d_VBlock_32 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Emit._.VCode
d_VCode_36 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Emit._.VFun
d_VFun_38 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Emit._.VIns
d_VIns_42 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Emit._.VBlock.body
d_body_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VBlock.params
d_params_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.blocks
d_blocks_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.entry
d_entry_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.frame
d_frame_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.name
d_name_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.params
d_params_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.VFun.retw
d_retw_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_286 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.Emit._.Writes
d_Writes_348 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_348 = erased
-- Once.LinCore.VCode.Compile.Emit.labOf
d_labOf_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_labOf_356 ~v0 v1 v2 = du_labOf_356 v1 v2
du_labOf_356 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_labOf_356 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> coe
             MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20
             (coe MAlonzo.Code.Once.CCC.Label.d_owner_14 (coe v2))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe MAlonzo.Code.Once.CCC.Label.d_path_16 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Once.CCC.Label.d_idx_18 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> coe
             MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe addInt (coe (1 :: Integer)) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.inlOp
d_inlOp_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inlOp_380 ~v0 ~v1 ~v2 v3 v4 v5 v6 = du_inlOp_380 v3 v4 v5 v6
du_inlOp_380 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inlOp_380 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_912 v0 v1 v2 v3
-- Once.LinCore.VCode.Compile.Emit.Emit.Kind
d_Kind_384 a0 a1 a2 a3 = ()
data T_Kind_384 = C_k'45'reg_386 | C_k'45'mem_388 | C_k'45'none_390
-- Once.LinCore.VCode.Compile.Emit.Emit.kind
d_kind_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
d_kind_394 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_kind_394 v5
du_kind_394 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
du_kind_394 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_390
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_390
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_386
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_386
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_388
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_388
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.wordsB
d_wordsB_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsB_398 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_wordsB_398 v4 v5
du_wordsB_398 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsB_398 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_wordsB_398 (coe v7) (coe v5))
                       (coe du_wordsB_398 (coe v8) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Emit.Emit.pureE
d_pureE_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_406 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pureE_406 v5
du_pureE_406 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_406 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.regK
d_regK_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Kind_384 -> Bool
d_regK_408 ~v0 ~v1 ~v2 ~v3 v4 = du_regK_408 v4
du_regK_408 :: T_Kind_384 -> Bool
du_regK_408 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         C_k'45'reg_386 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.regSig
d_regSig_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_regSig_410 ~v0 ~v1 ~v2 v3 v4 = du_regSig_410 v3 v4
du_regSig_410 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_regSig_410 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_inlOp_380 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_pureE_406
            (coe
               MAlonzo.Code.Once.SigOp.Info.du_effect_216
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_wordsB_398
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe
               du_regK_408
               (coe
                  du_kind_394
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))))))
-- Once.LinCore.VCode.Compile.Emit.Emit.regSigL
d_regSigL_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
d_regSigL_414 ~v0 ~v1 ~v2 v3 v4 v5 = du_regSigL_414 v3 v4 v5
du_regSigL_414 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
du_regSigL_414 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            du_inlOp_380 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_inlineL_918 v0
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)) v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_pureE_406
            (coe
               MAlonzo.Code.Once.SigOp.Info.du_effect_216
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_wordsB_398
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe
               du_regK_408
               (coe
                  du_kind_394
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))))))
-- Once.LinCore.VCode.Compile.Emit.Emit.Loc
d_Loc_420 a0 a1 a2 a3 = ()
data T_Loc_420 = C_lr_422 Integer | C_ls_424 Integer | C_lo_426
-- Once.LinCore.VCode.Compile.Emit.Emit.eqLoc
d_eqLoc_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> T_Loc_420 -> Bool
d_eqLoc_428 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_eqLoc_428 v4 v5
du_eqLoc_428 :: T_Loc_420 -> T_Loc_420 -> Bool
du_eqLoc_428 v0 v1
  = case coe v0 of
      C_lr_422 v2
        -> case coe v1 of
             C_lr_422 v3 -> coe eqInt (coe v2) (coe v3)
             C_ls_424 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ls_424 v2
        -> case coe v1 of
             C_lr_422 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_ls_424 v3 -> coe eqInt (coe v2) (coe v3)
             C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_lo_426
        -> case coe v1 of
             C_lr_422 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_ls_424 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.tmpL
d_tmpL_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
d_tmpL_454 ~v0 ~v1 ~v2 ~v3 v4 = du_tmpL_454 v4
du_tmpL_454 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
du_tmpL_454 v0
  = case coe v0 of
      [] -> coe C_lo_426
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> let v5 = coe du_tmpL_454 (coe v2) in
                  coe
                    (case coe v3 of
                       C_ls_424 v6
                         -> case coe v4 of
                              C_ls_424 v7
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe eqInt (coe v6) (coe v7)) (coe du_tmpL_454 (coe v2))
                                     (coe C_ls_424 (coe (0 :: Integer)))
                              _ -> coe v5
                       _ -> coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.pairStep
d_pairStep_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairStep_466 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_pairStep_466 v4 v5 v6
du_pairStep_466 ::
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairStep_466 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqLoc_428 (coe v0) (coe v1)) (coe v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
         (coe v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.moveL
d_moveL_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_moveL_474 ~v0 ~v1 ~v2 ~v3 v4 = du_moveL_474 v4
du_moveL_474 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_moveL_474 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v1 of
             C_lr_422 v3
               -> case coe v2 of
                    C_lr_422 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_lo_426
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ls_424 v3
               -> case coe v2 of
                    C_lr_422 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    C_lo_426
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_lo_426
               -> case coe v2 of
                    C_lr_422 v3
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v3
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v3)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.readBy
d_readBy_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readBy_500 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_readBy_500 v4 v5
du_readBy_500 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_readBy_500 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe du_eqLoc_428 (coe v4) (coe v0))
                    (coe du_readBy_500 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.pick
d_pick_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick_510 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_pick_510 v4 v5 v6
du_pick_510 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick_510 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_readBy_500
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)) (coe v0))
             (coe
                du_pick_510 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1))
                (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v4))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.redirect
d_redirect_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_redirect_524 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_redirect_524 v4 v5 v6
du_redirect_524 ::
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_redirect_524 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_eqLoc_428 (coe v3) (coe v1)) (coe v0) (coe v3))
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.pmGo
d_pmGo_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmGo_534 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                d_pmStep_536 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe v6)
                (coe
                   du_pick_510 (coe v6)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v6)))
-- Once.LinCore.VCode.Compile.Emit.Emit.pmStep
d_pmStep_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmStep_536 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                    (coe
                       d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v6 of
             [] -> coe v6
             (:) v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v11) (coe v4))
                           (coe
                              d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_map_22
                                    (coe du_redirect_524 (coe v4) (coe v11)) (coe v9))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.pmSeq
d_pmSeq_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmSeq_572 v0 v1 v2 v3 v4
  = coe
      d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_tmpL_454 (coe v4))
      (coe
         addInt
         (coe
            addInt (coe (1 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
      (coe v4)
-- Once.LinCore.VCode.Compile.Emit.Emit.movesL
d_movesL_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesL_576 ~v0 ~v1 ~v2 ~v3 v4 = du_movesL_576 v4
du_movesL_576 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesL_576 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_moveL_474 (coe v1)) (coe du_movesL_576 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.stepB
d_stepB_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
d_stepB_582 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_stepB_582 v4 v5 v6
du_stepB_582 :: T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
du_stepB_582 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqLoc_428 (coe v2) (coe v1)) (coe v0) (coe v2)
-- Once.LinCore.VCode.Compile.Emit.Emit.backL
d_backL_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
d_backL_590 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_backL_590 v4 v5
du_backL_590 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
du_backL_590 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_stepB_582 (coe v4) (coe v5) (coe du_backL_590 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.tgtOf
d_tgtOf_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_tgtOf_602 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_tgtOf_602 v4 v5
du_tgtOf_602 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_tgtOf_602 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe du_eqLoc_428 (coe v0) (coe v5))
                    (coe du_tgtOf_602 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.allM
d_allM_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allM_612 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_allM_612 v4 v5
du_allM_612 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_allM_612 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allM_612 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.srcOf
d_srcOf_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_srcOf_622 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_srcOf_622 v4 v5
du_srcOf_622 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_srcOf_622 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe du_eqLoc_428 (coe v0) (coe v4))
                    (coe du_srcOf_622 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.rdOK
d_rdOK_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_rdOK_632 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_rdOK_632 v4 v5 v6
du_rdOK_632 ::
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_rdOK_632 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_srcOf_622 (coe v0 v5) (coe v2))
                    (coe
                       du_rdOK_632
                       (coe
                          (\ v7 -> coe v0 (coe du_stepB_582 (coe v5) (coe v6) (coe v7))))
                       (coe v4) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.inMs
d_inMs_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
d_inMs_650 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_inMs_650 v4 v5
du_inMs_650 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
du_inMs_650 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe du_eqLoc_428 (coe v1) (coe du_tmpL_454 (coe v0)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe du_srcOf_622 (coe v1) (coe v0))
         (coe du_tgtOf_602 (coe v1) (coe v0)))
-- Once.LinCore.VCode.Compile.Emit.Emit.isLo
d_isLo_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 -> Bool
d_isLo_656 ~v0 ~v1 ~v2 ~v3 v4 = du_isLo_656 v4
du_isLo_656 :: T_Loc_420 -> Bool
du_isLo_656 v0
  = case coe v0 of
      C_lr_422 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_ls_424 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.loOK
d_loOK_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_loOK_658 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_loOK_658 v4 v5
du_loOK_658 ::
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_loOK_658 v0 v1
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v2 of
                    C_ls_424 v4
                      -> case coe v3 of
                           C_ls_424 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                           _ -> coe v0
                    _ -> coe v0
             _ -> MAlonzo.RTE.mazUnreachableError
      else (case coe v1 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
                -> coe
                     MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                     (coe
                        MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isLo_656 (coe v2)))
                     (coe
                        MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isLo_656 (coe v3)))
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Emit.Emit.pmOK
d_pmOK_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_pmOK_664 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_pmOK_664 v4 v5
du_pmOK_664 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_pmOK_664 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_allM_612
         (coe
            (\ v2 ->
               coe
                 du_eqLoc_428
                 (coe
                    du_backL_590 (coe v1)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))))
         (coe v0))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_allM_612
            (coe
               (\ v2 ->
                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe
                       du_eqLoc_428
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                       (coe du_tmpL_454 (coe v0)))
                    (coe
                       du_tgtOf_602
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)) (coe v0))))
            (coe v1))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_rdOK_632 (coe (\ v2 -> v2)) (coe v1) (coe v0))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  du_allM_612
                  (coe
                     (\ v2 ->
                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             du_inMs_650 (coe v0)
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
                          (coe
                             du_inMs_650 (coe v0)
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))))
                  (coe v1))
               (coe
                  du_allM_612
                  (coe du_loOK_658 (coe du_isLo_656 (coe du_tmpL_454 (coe v0))))
                  (coe v1)))))
-- Once.LinCore.VCode.Compile.Emit.Emit.maxN
d_maxN_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] -> Integer
d_maxN_678 ~v0 ~v1 ~v2 ~v3 v4 = du_maxN_678 v4
du_maxN_678 :: [Integer] -> Integer
du_maxN_678 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe du_maxN_678 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.namesI
d_namesI_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_namesI_684 ~v0 ~v1 ~v2 ~v3 v4 = du_namesI_684 v4
du_namesI_684 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_namesI_684 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.bufI
d_bufI_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_796 ~v0 ~v1 ~v2 ~v3 v4 = du_bufI_796 v4
du_bufI_796 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_bufI_796 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                addInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeC
d_sizeC_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_826 ~v0 ~v1 ~v2 ~v3 v4 = du_sizeC_826 v4
du_sizeC_826 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_826 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_maxN_678 (coe du_namesI_684 (coe v1)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_sizeC_826 (coe v2))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_bufI_796 (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_sizeC_826 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_678 (coe v2))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_maxN_678
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_678 (coe v1))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeBs
d_sizeBs_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_850 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sizeBs_850 v4 v5
du_sizeBs_850 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_850 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_sizeBs_850 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_maxN_678
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            du_sizeC_826
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.List.Base.du_length_268
                         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_sizeC_826
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeF
d_sizeF_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_862 ~v0 ~v1 ~v2 ~v3 v4 = du_sizeF_862 v4
du_sizeF_862 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_862 v0
  = coe
      du_sizeBs_850
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               du_maxN_678
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_sizeC_826
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_sizeC_826
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))))
-- Once.LinCore.VCode.Compile.Emit.Emit.usesC
d_usesC_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesC_868 ~v0 ~v1 ~v2 ~v3 v4 = du_usesC_868 v4
du_usesC_868 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesC_868 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350 (coe v1))
             (coe du_usesC_868 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.usesF
d_usesF_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_usesF_890 ~v0 ~v1 ~v2 ~v3 v4 = du_usesF_890 v4
du_usesF_890 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_usesF_890 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.List.Base.du__'43''43'__32
              (coe
                 du_usesC_868
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
      (coe
         du_usesC_868
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
-- Once.LinCore.VCode.Compile.Emit.Emit.countN
d_countN_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> [Integer] -> Integer
d_countN_898 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_countN_898 v4 v5
du_countN_898 :: Integer -> [Integer] -> Integer
du_countN_898 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_898 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.inRegsN
d_inRegsN_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> Bool
d_inRegsN_908 ~v0 ~v1 v2 ~v3 v4 = du_inRegsN_908 v2 v4
du_inRegsN_908 :: Integer -> Integer -> Bool
du_inRegsN_908 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.argsInRegs
d_argsInRegs_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> Bool
d_argsInRegs_912 ~v0 ~v1 v2 ~v3 v4 = du_argsInRegs_912 v2 v4
du_argsInRegs_912 :: Integer -> Integer -> Bool
du_argsInRegs_912 v0 v1
  = coe
      du_inRegsN_908 (coe v0)
      (coe
         addInt
         (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1112)
         (coe v1))
-- Once.LinCore.VCode.Compile.Emit.Emit.retsC
d_retsC_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_916 ~v0 ~v1 ~v2 ~v3 v4 = du_retsC_916 v4
du_retsC_916 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_916 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_retsC_916 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Data.List.Base.du_length_268 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.retsF
d_retsF_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_938 ~v0 ~v1 ~v2 ~v3 v4 = du_retsF_938 v4
du_retsF_938 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_938 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 ->
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
              (coe
                 du_retsC_916
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
      (coe
         du_retsC_916
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.sl
d_sl_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_sl_958 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_sl_958 v2 v5 v7 v9
du_sl_958 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_sl_958 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Slot.d_slot_24 (coe v0)
      (coe v1) (coe v2 v3)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.inReg
d_inReg_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_inReg_962 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9
  = du_inReg_962 v2 v7 v9
du_inReg_962 :: Integer -> (Integer -> Integer) -> Integer -> Bool
du_inReg_962 v0 v1 v2 = coe ltInt (coe v1 v2) (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.gp
d_gp_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_966 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 = du_gp_966 v7 v9
du_gp_966 ::
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_966 v0 v1
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0 v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.locN
d_locN_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_locN_970 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_locN_970 v2 v5 v7 v9
du_locN_970 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_locN_970 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3)) (coe v2 v3)
      (coe
         addInt (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe v0))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.get
d_get_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_get_974 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_get_974 v2 v5 v7 v9 v10
du_get_974 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_get_974 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v4))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
            (coe du_gp_966 (coe v2) (coe v4)))
         (coe v3))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
               (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v4))))
         (coe v3))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regOr
d_regOr_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_regOr_980 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10
  = du_regOr_980 v2 v7 v9 v10
du_regOr_980 ::
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_regOr_980 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v1) (coe v3))
      (coe du_gp_966 (coe v1) (coe v3)) (coe v2)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.ldOr
d_ldOr_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_ldOr_986 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_ldOr_986 v2 v5 v7 v9 v10
du_ldOr_986 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_ldOr_986 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v4))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe du_get_974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.put
d_put_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_put_992 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_put_992 v2 v5 v7 v9
du_put_992 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_put_992 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe du_gp_966 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
               (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.into
d_into_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_into_996 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_into_996 v2 v5 v7 v9 v10
du_into_996 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_into_996 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 (coe v4)
            (coe du_gp_966 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 (coe v4)
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                  (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litInto
d_litInto_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_litInto_1002 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_litInto_1002 v2 v5 v7 v9 v10
du_litInto_1002 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_litInto_1002 v0 v1 v2 v3 v4
  = let v5
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
              (coe du_put_992 (coe v0) (coe v1) (coe v2) (coe v3)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v6 v7
           -> case coe v7 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
                  -> coe du_into_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toSlot
d_toSlot_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_toSlot_1012 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_toSlot_1012 v2 v5 v7 v9 v10
du_toSlot_1012 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_toSlot_1012 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
            (coe du_gp_966 (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v4)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                  (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v4)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromSlot
d_fromSlot_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_fromSlot_1018 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_fromSlot_1018 v2 v5 v7 v9 v10
du_fromSlot_1018 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_fromSlot_1018 v0 v1 v2 v3 v4
  = coe
      du_into_996 (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.base
d_base_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_1024 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_base_1024 v2 v5 v7 v9
du_base_1024 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_1024 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe du_gp_966 (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                     (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.lab
d_lab_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_1028 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_lab_1028 v4 v9
du_lab_1028 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_1028 v0 v1 = coe du_labOf_356 (coe v0) (coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toBuf
d_toBuf_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_toBuf_1032 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_toBuf_1032 v2 v5 v7 v9 v10
du_toBuf_1032 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_toBuf_1032 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toSlot_1012 (coe v0) (coe v1) (coe v2) (coe v5) (coe v3))
             (coe
                du_toBuf_1032 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromBuf
d_fromBuf_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_fromBuf_1042 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_fromBuf_1042 v2 v5 v7 v9 v10
du_fromBuf_1042 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_fromBuf_1042 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_fromSlot_1018 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe
                du_fromBuf_1042 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.locOf
d_locOf_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
d_locOf_1052 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_locOf_1052 v2 v5 v7 v9
du_locOf_1052 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> T_Loc_420
du_locOf_1052 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe C_lr_422 (coe v2 v3))
      (coe C_ls_424 (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pairsL
d_pairsL_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsL_1056 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_pairsL_1056 v2 v5 v7 v9 v10
du_pairsL_1056 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsL_1056 v0 v1 v2 v3 v4
  = case coe v3 of
      [] -> coe v3
      (:) v5 v6
        -> case coe v4 of
             [] -> coe v4
             (:) v7 v8
               -> coe
                    du_pairStep_466
                    (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v5))
                    (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe du_pairsL_1056 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pairsA
d_pairsA_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsA_1072 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_pairsA_1072 v2 v5 v7 v9 v10
du_pairsA_1072 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsA_1072 v0 v1 v2 v3 v4
  = case coe v3 of
      [] -> coe v3
      (:) v5 v6
        -> case coe v4 of
             [] -> coe v4
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_pairsA_1072 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.differ
d_differ_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_1088 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_differ_1088 v2 v5 v7 v9 v10
du_differ_1088 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_1088 v0 v1 v2 v3 v4
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3)
      (:) v5 v6
        -> case coe v4 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v4)
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       eqInt (coe du_locN_970 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locN_970 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_differ_1088 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_differ_1088 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                du_differ_1088 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufMoves
d_bufMoves_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bufMoves_1106 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_bufMoves_1106 v2 v5 v7 v9 v10
du_bufMoves_1106 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bufMoves_1106 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1032 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_differ_1088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
      (coe
         du_fromBuf_1042 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_differ_1088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.movesChk
d_movesChk_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesChk_1112 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_movesChk_1112 v2 v5 v7 v9 v10 v11
du_movesChk_1112 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesChk_1112 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_pmOK_664
         (coe du_pairsA_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe v5))
      (coe du_movesL_576 (coe v5))
      (coe du_bufMoves_1106 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.movesTo
d_movesTo_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesTo_1120 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_movesTo_1120 v0 v1 v2 v3 v5 v7 v9 v10 v11
du_movesTo_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesTo_1120 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_movesChk_1112 (coe v2) (coe v4) (coe v5) (coe v8) (coe v6 v7)
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe
            du_pairsL_1056 (coe v2) (coe v4) (coe v5) (coe v8) (coe v6 v7)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.goto
d_goto_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_goto_1128 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_goto_1128 v4 v9 v10
du_goto_1128 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_goto_1128 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v2) (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612
               (coe du_lab_1028 (coe v0) (coe v2))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.jumpTo
d_jumpTo_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_jumpTo_1134 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12
  = du_jumpTo_1134 v0 v1 v2 v3 v4 v5 v7 v9 v10 v11 v12
du_jumpTo_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_jumpTo_1134 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
         (coe v6) (coe v7) (coe v9) (coe v10))
      (coe du_goto_1128 (coe v4) (coe v8) (coe v9))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.argC
d_argC_1144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_argC_1144 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_argC_1144 v2 v5 v7 v9 v10
du_argC_1144 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_argC_1144 v0 v1 v2 v3 v4
  = case coe v3 of
      C_k'45'reg_386
        -> case coe v4 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                          (coe (0 :: Integer)))
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                       (coe v4))
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       du_get_974 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_388
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_k'45'none_390
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.ansC
d_ansC_1152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_ansC_1152 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_ansC_1152 v9 v10
du_ansC_1152 ::
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_ansC_1152 v0 v1
  = case coe v0 of
      C_k'45'reg_386 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_388
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_390 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.outC
d_outC_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_outC_1160 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_outC_1160 v2 v5 v7 v9 v10 v11
du_outC_1160 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_outC_1160 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_k'45'reg_386
        -> case coe v5 of
             [] -> coe v5
             (:) v6 v7 -> coe du_put_992 (coe v0) (coe v1) (coe v2) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_388
        -> coe du_fromBuf_1042 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      C_k'45'none_390 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.areaIf
d_areaIf_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_areaIf_1176 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_areaIf_1176 v9
du_areaIf_1176 ::
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_areaIf_1176 v0
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callArea
d_callArea_1178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callArea_1178 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_callArea_1178 v2 v5 v7 v9
du_callArea_1178 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callArea_1178 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1032 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
               (coe (0 :: Integer)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toRegsP
d_toRegsP_1182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_toRegsP_1182 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_toRegsP_1182 v2 v5 v7 v9 v10
du_toRegsP_1182 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_toRegsP_1182 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe C_lr_422 (coe v3)))
             (coe
                du_toRegsP_1182 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromRegsP
d_fromRegsP_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_fromRegsP_1192 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_fromRegsP_1192 v2 v5 v7 v9 v10
du_fromRegsP_1192 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_fromRegsP_1192 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_lr_422 (coe v3))
                (coe du_locOf_1052 (coe v0) (coe v1) (coe v2) (coe v5)))
             (coe
                du_fromRegsP_1192 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.dropSame
d_dropSame_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_dropSame_1202 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_dropSame_1202 v9
du_dropSame_1202 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_dropSame_1202 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    du_pairStep_466 (coe v3) (coe v4) (coe du_dropSame_1202 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regPairs
d_regPairs_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_regPairs_1210 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_regPairs_1210 v9 v10 v11
du_regPairs_1210 ::
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_regPairs_1210 v0 v1 v2
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe C_lr_422 (coe addInt (coe v0) (coe v1)))
                   (coe C_ls_424 (coe v1)))
                (coe
                   du_regPairs_1210 (coe v0)
                   (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufPairs
d_bufPairs_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bufPairs_1222 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_bufPairs_1222 v9 v10 v11
du_bufPairs_1222 ::
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bufPairs_1222 v0 v1 v2
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_ls_424 (coe v1))
                   (coe C_lr_422 (coe addInt (coe v0) (coe v1))))
                (coe
                   du_bufPairs_1222 (coe v0)
                   (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regsToBuf
d_regsToBuf_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_regsToBuf_1234 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_regsToBuf_1234 v9 v10
du_regsToBuf_1234 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_regsToBuf_1234 v0 v1
  = coe
      du_movesL_576
      (coe du_regPairs_1210 (coe v0) (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufToRegs
d_bufToRegs_1240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bufToRegs_1240 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_bufToRegs_1240 v9 v10
du_bufToRegs_1240 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bufToRegs_1240 v0 v1
  = coe
      du_movesL_576
      (coe du_bufPairs_1222 (coe v0) (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.viaQ
d_viaQ_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_viaQ_1246 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_viaQ_1246 v9 v10 v11
du_viaQ_1246 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_viaQ_1246 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_pmOK_664 (coe v0) (coe v1)) (coe du_movesL_576 (coe v1))
      (coe v2)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.namesToRegs
d_namesToRegs_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_namesToRegs_1254 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_namesToRegs_1254 v0 v1 v2 v3 v5 v7 v9 v10
du_namesToRegs_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_namesToRegs_1254 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_viaQ_1246
      (coe du_toRegsP_1182 (coe v2) (coe v4) (coe v5) (coe v6) (coe v7))
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe
            du_dropSame_1202
            (coe
               du_toRegsP_1182 (coe v2) (coe v4) (coe v5) (coe v6) (coe v7))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_toBuf_1032 (coe v2) (coe v4) (coe v5) (coe (0 :: Integer))
            (coe v7))
         (coe
            du_bufToRegs_1240 (coe v6)
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v7)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regsToNames
d_regsToNames_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_regsToNames_1260 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_regsToNames_1260 v0 v1 v2 v3 v5 v7 v9 v10
du_regsToNames_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_regsToNames_1260 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_viaQ_1246
      (coe
         du_fromRegsP_1192 (coe v2) (coe v4) (coe v5) (coe v6) (coe v7))
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe
            du_dropSame_1202
            (coe
               du_fromRegsP_1192 (coe v2) (coe v4) (coe v5) (coe v6) (coe v7))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_regsToBuf_1234 (coe v6)
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v7))
         (coe
            du_fromBuf_1042 (coe v2) (coe v4) (coe v5) (coe (0 :: Integer))
            (coe v7)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callPass
d_callPass_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callPass_1266 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_callPass_1266 v0 v1 v2 v3 v5 v7 v9 v10
du_callPass_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callPass_1266 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_argsInRegs_912 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v6))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_namesToRegs_1254 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5)
            (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1112)
            (coe v6))
         (coe
            du_areaIf_1176
            (coe
               du_inRegsN_908 (coe v2)
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v7))))
      (coe du_callArea_1178 (coe v2) (coe v4) (coe v5) (coe v6))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callBack
d_callBack_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callBack_1272 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_callBack_1272 v0 v1 v2 v3 v5 v7 v9
du_callBack_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callBack_1272 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_inRegsN_908 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v6))
      (coe
         du_regsToNames_1260 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe (0 :: Integer)) (coe v6))
      (coe
         du_fromBuf_1042 (coe v2) (coe v4) (coe v5) (coe (0 :: Integer))
         (coe v6))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.vopBuf
d_vopBuf_1276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_vopBuf_1276 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_vopBuf_1276 v2 v5 v7 v9 v10 v11
du_vopBuf_1276 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_vopBuf_1276 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1032 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_argC_1144 (coe v0) (coe v1) (coe v2)
            (coe
               du_kind_394
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
            (coe v4))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_ansC_1152
               (coe
                  du_kind_394
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3712
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3)))
               (coe
                  du_outC_1160 (coe v0) (coe v1) (coe v2)
                  (coe
                     du_kind_394
                     (coe
                        MAlonzo.Code.Once.SigOp.Info.d_conB_122
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
                  (coe MAlonzo.Code.Data.List.Base.du_length_268 v4) (coe v5)))))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.spillRegs
d_spillRegs_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillRegs_1290 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_spillRegs_1290
du_spillRegs_1290 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillRegs_1290
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.spillFor
d_spillFor_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillFor_1292 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_spillFor_1292 v3 v9 v10
du_spillFor_1292 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillFor_1292 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_936 v0
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)) v2)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_spillRegs_1290)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.consR
d_consR_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_1298 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_consR_1298 v9 v10 v11
du_consR_1298 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_1298 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v4))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.Mem′
d_Mem'8242'_1312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> [Integer] -> ()
d_Mem'8242'_1312 = erased
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litO
d_litO_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
d_litO_1314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_litO_1314 v9
du_litO_1314 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
du_litO_1314 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litsM
d_litsM_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
d_litsM_1320 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_litsM_1320 v9 v10 v11
du_litsM_1320 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
du_litsM_1320 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v2 of
             0 -> coe du_litO_1314 (coe v0 v3)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_litsM_1320 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.okO
d_okO_1340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
d_okO_1340 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_okO_1340 v3 v9
du_okO_1340 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
du_okO_1340 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v2 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_920 (coe v0)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_922 (coe v0)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.srcO
d_srcO_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680
d_srcO_1342 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_srcO_1342 v9
du_srcO_1342 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680
du_srcO_1342 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676 (coe v1)
                (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3696
             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opRegs
d_opRegs_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRegs_1352 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v11) (coe v11))
      (:) v12 v13
        -> coe
             d_opAt_1354 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v9 v12) (coe v12)
             (coe v10) (coe v13)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opAt
d_opAt_1354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opAt_1354 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> coe
             d_opKn_1356 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9)
             (coe du_okO_1340 (coe v3) (coe v14)) (coe v14) (coe v12) (coe v13)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v11))
             (coe
                du_consR_1298
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786
                   (coe du_gp_966 (coe v7) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v12) (coe v13)))
             (coe
                d_opLd_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                      (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v11))))
                (coe v12) (coe v13))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opKn
d_opKn_1356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opKn_1356 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = if coe v10
      then coe
             du_consR_1298 (coe v11)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v12) (coe v13))
      else coe
             d_opLd_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe du_srcO_1342 (coe v11))
             (coe v12) (coe v13)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opLd
d_opLd_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opLd_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v11 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v13 v14
        -> coe
             du_consR_1298
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 (coe v13))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 (coe v10)
                   (coe v13))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v14) (coe v12))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.noMem
d_noMem_1422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_noMem_1422 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_noMem_1422
du_noMem_1422 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_noMem_1422 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.vopReg
d_vopReg_1424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_vopReg_1424 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12
  = du_vopReg_1424 v2 v5 v7 v9 v10 v11 v12
du_vopReg_1424 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_vopReg_1424 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              du_vopBuf_1276 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
              (coe v5) in
    coe
      (case coe v5 of
         (:) v8 v9
           -> case coe v9 of
                []
                  -> case coe v6 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                         -> case coe v10 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                                -> coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v11)
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                        (coe du_inReg_962 (coe v0) (coe v2) (coe v8))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694
                                                    (coe v3))
                                                 (coe v12) (coe du_gp_966 (coe v2) (coe v8))))
                                           (coe v9))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694
                                                    (coe v3))
                                                 (coe v12)
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                                                    (coe
                                                       du_sl_958 (coe v0) (coe v1) (coe v2)
                                                       (coe v8))))
                                              (coe v9))))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.insC
d_insC_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_insC_1442 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_locN_970 (coe v2) (coe v5) (coe v7) (coe v11))
                (coe du_locN_970 (coe v2) (coe v5) (coe v7) (coe v10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_962 (coe v2) (coe v7) (coe v11))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                            (coe du_gp_966 (coe v7) (coe v11)))
                         (coe du_gp_966 (coe v7) (coe v10)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                         (coe du_gp_966 (coe v7) (coe v11))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                            (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   du_into_996 (coe v2) (coe v5) (coe v7) (coe v10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v11))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v11)))
             (coe
                du_into_996 (coe v2) (coe v5) (coe v7) (coe v10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v11)))
                      (coe v12))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_962 (coe v2) (coe v7) (coe v12))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe du_gp_966 (coe v7) (coe v12))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v10)))
                         (coe v11)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                            (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v12))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v10)))
                            (coe v11)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v11)))
             (coe
                du_into_996 (coe v2) (coe v5) (coe v7) (coe v10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3688
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v11)))
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_alloc'45'any_924 (coe v3))
                (coe du_inReg_962 (coe v2) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3716
                   (coe du_gp_966 (coe v7) (coe v10)) (coe v11))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3716
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11))
                (coe du_put_992 (coe v2) (coe v5) (coe v7) (coe v10)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_974 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3722
                   (coe v11))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v10 v11 v12
        -> coe
             du_litInto_1002 (coe v2) (coe v5) (coe v7) (coe v11)
             (coe v1 v10 v12)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v10 v11
        -> coe
             du_into_996 (coe v2) (coe v5) (coe v7) (coe v10)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3690 (coe v11))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v10 v11
        -> coe
             du_into_996 (coe v2) (coe v5) (coe v7) (coe v10)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3698 (coe v11))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_regSig_410 (coe v3) (coe v10))
             (coe
                du_vopReg_1424 (coe v2) (coe v5) (coe v7) (coe v10) (coe v11)
                (coe v12)
                (coe
                   d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (\ v13 -> coe du_noMem_1422)
                   (coe
                      du_spillFor_1292 (coe v3) (coe v10)
                      (coe du_litsM_1320 (\ v13 -> coe du_noMem_1422) (coe v11)))
                   (coe v11)))
             (coe
                du_vopBuf_1276 (coe v2) (coe v5) (coe v7) (coe v10) (coe v11)
                (coe v12))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_974 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_846))
                (coe du_put_992 (coe v2) (coe v5) (coe v7) (coe v10)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_974 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_848))
                (coe du_put_992 (coe v2) (coe v5) (coe v7) (coe v10)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_callPass_1266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v11) (coe v12))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3622
                      (coe v10)))
                (coe
                   du_callBack_1272 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                   (coe v7) (coe v12)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v10 v11 v12 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_974 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3688
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v11 (1 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3714)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_callPass_1266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                            (coe v7) (coe v12) (coe v13))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3706)
                            (coe
                               du_callBack_1272 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                               (coe v7) (coe v13)))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_ldOr_986 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v10))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_ldOr_986 (coe v2) (coe v5) (coe v7)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v11))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3726
                      (coe v12)
                      (coe
                         du_regOr_980 (coe v2) (coe v7)
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v10))
                      (coe
                         du_regOr_980 (coe v2) (coe v7)
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v11)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3628
                      (coe du_gp_966 (coe v7) (coe v10))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3628
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630
                      (coe du_gp_966 (coe v7) (coe v10))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v10 v11
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3632
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_1024 (coe v2) (coe v5) (coe v7) (coe v10)))
                      (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862
                      (coe du_gp_966 (coe v7) (coe v10)) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_864
                      (coe du_gp_966 (coe v7) (coe v10)) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_864
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866
                      (coe du_gp_966 (coe v7) (coe v10)) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868
                      (coe du_gp_966 (coe v7) (coe v10)) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_870))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 (coe v10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_962 (coe v2) (coe v7) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634
                      (coe du_gp_966 (coe v7) (coe v10))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                         (coe du_sl_958 (coe v2) (coe v5) (coe v7) (coe v10))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_callPass_1266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v11) (coe v12))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636
                      (coe v10)))
                (coe
                   du_callBack_1272 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                   (coe v7) (coe v12)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.retOut
d_retOut_1562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_retOut_1562 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_retOut_1562 v2 v5 v7 v9 v10
du_retOut_1562 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_retOut_1562 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_962 (coe v0) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                      (coe du_gp_966 (coe v2) (coe v5))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                            (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v5))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                du_retOut_1562 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.testC
d_testC_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_testC_1572 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_testC_1572 v2 v5 v7 v9
du_testC_1572 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_testC_1572 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_962 (coe v0) (coe v2) (coe v3))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674
                  (coe du_sl_958 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.br
d_br_1576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_br_1576 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10 v11
  = du_br_1576 v2 v7 v9 v10 v11
du_br_1576 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_br_1576 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_836
            (coe
               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
               (coe du_inReg_962 (coe v0) (coe v1) (coe v2))
               (coe du_gp_966 (coe v1) (coe v2))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
         (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brtK
d_brtK_1584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtK_1584 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12 v13
            v14 v15 v16
  = du_brtK_1584 v4 v9 v10 v11 v12 v13 v14 v15 v16
du_brtK_1584 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtK_1584 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      []
        -> case coe v8 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v5) (coe v1))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                (coe du_lab_1028 (coe v0) (coe v6)))
                             (coe v8))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                (coe du_lab_1028 (coe v0) (coe v5)))
                             (coe du_goto_1128 (coe v0) (coe v1) (coe v6)))))
                    (coe v2)
             (:) v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                             (coe du_lab_1028 (coe v0) (coe v5)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                (coe du_goto_1128 (coe v0) (coe v1) (coe v6))))))
                    (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v9 v10
        -> case coe v8 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                             (coe du_lab_1028 (coe v0) (coe v6)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                (coe du_goto_1128 (coe v0) (coe v1) (coe v5))))))
                    (coe v2)
             (:) v11 v12
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                             (coe du_lab_1028 (coe v0) (coe v2)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612
                                         (coe du_lab_1028 (coe v0) (coe v6))))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                                         (coe
                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3610
                                            (coe du_lab_1028 (coe v0) (coe v2))))
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                            (coe du_goto_1128 (coe v0) (coe v1) (coe v5))))))))))
                    (coe addInt (coe (1 :: Integer)) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brtC
d_brtC_1650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtC_1650 ~v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_brtC_1650 v2 v4 v5 v7 v9 v10 v11
du_brtC_1650 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtC_1650 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_brtK_1584 (coe v1) (coe v4) (coe v5)
      (coe du_testC_1572 (coe v0) (coe v2) (coe v3) (coe v6))
      (coe du_br_1576 (coe v0) (coe v3) (coe v6))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpOfE
d_cmpOfE_1662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
d_cmpOfE_1662 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_cmpOfE_1662 v11
du_cmpOfE_1662 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_cmpOfE_1662 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v4 of
                MAlonzo.Code.Once.Arith.Machine.IR.C_acmp_46 v7 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v11
                         -> case coe v11 of
                              MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v15
                                -> case coe v2 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                       -> case coe v15 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                              -> case coe v9 of
                                                   MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v23
                                                            -> case coe v23 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                   -> coe
                                                                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                        (coe v7)
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brc
d_brc_1666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_brc_1666 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12 v13
  = du_brc_1666 v9 v10 v11 v12 v13
du_brc_1666 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_brc_1666 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838 (coe v0)
            (coe v1) (coe v2))
         (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.orC
d_orC_1678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_orC_1678 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_orC_1678 v9 v10
du_orC_1678 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_orC_1678 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.consT
d_consT_1686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consT_1686 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_consT_1686 v9 v10
du_consT_1686 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consT_1686 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.once
d_once_1694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_once_1694 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_once_1694 v8 v9
du_once_1694 :: [Integer] -> Integer -> Bool
du_once_1694 v0 v1
  = coe
      eqInt (coe du_countN_898 (coe v1) (coe v0)) (coe (1 :: Integer))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.atH
d_atH_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_atH_1698 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_atH_1698 v9 v10 v11
du_atH_1698 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_atH_1698 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fuse?
d_fuse'63'_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
d_fuse'63'_1706 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_fuse'63'_1706 v2 v3 v7 v8 v9 v10 v11 v12
du_fuse'63'_1706 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
du_fuse'63'_1706 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_regSig_410 (coe v1) (coe v6))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_inReg_962 (coe v0) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_once_1694 (coe v3) (coe v4))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v7)))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regO
d_regO_1716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_regO_1716 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_regSigL_414 (coe v3) (coe v10)
         (coe du_litsM_1320 (coe v9) (coe v11)))
      (coe
         d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9)
         (coe
            du_spillFor_1292 (coe v3) (coe v10)
            (coe du_litsM_1320 (coe v9) (coe v11)))
         (coe v11))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.orM
d_orM_1726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_1726 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_orM_1726 v10 v11
du_orM_1726 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_1726 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.flipS
d_flipS_1734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_flipS_1734 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_flipS_1734 v9 v10 v11
du_flipS_1734 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_flipS_1734 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
             (coe
                MAlonzo.Code.Once.Spec.Type.C__'42'__22
                (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                (coe MAlonzo.Code.Once.Spec.Type.C_Int_32))
             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe
                MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'block'45'info_48
                (coe
                   MAlonzo.Code.Once.Arith.SigOp.Compare.C_int'45'c_10
                   (coe MAlonzo.Code.Once.Arith.CmpOp.d_c'45'not_60 (coe v2))))
      else coe v1
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.viaS
d_viaS_1744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_viaS_1744 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_viaS_1744 v9 v10 v11
du_viaS_1744 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_viaS_1744 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_flipS_1734 (coe v0) (coe v1) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagS
d_tagS_1756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_tagS_1756 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12 v13
  = du_tagS_1756 v2 v7 v8 v9 v10 v11 v12 v13
du_tagS_1756 ::
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_tagS_1756 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe eqInt (coe v5) (coe v7))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_once_1694 (coe v2) (coe v5))
            (coe du_inReg_962 (coe v0) (coe v1) (coe v6))))
      (coe
         du_viaS_1744 (coe v3) (coe v4)
         (coe
            du_cmpOfE_1662
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_sem_118
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v4)))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pickL
d_pickL_1770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_1770 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_pickL_1770 v10 v11 v12
du_pickL_1770 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_1770 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.codeC
d_codeC_1780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_1780 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v13 v14
        -> coe
             d_seqC_1784 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)
             (coe v14)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_jumpTo_1134 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v7) (coe v9) (coe v10) (coe v13) (coe v14))
             (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v13 v14 v15 v16 v17
        -> coe
             du_brtC_1650 v2 v4 v5 v7 v10 v11 v13 v14 v16
             (coe
                du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v9) (coe v14) (coe v15))
             (coe
                du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v9) (coe v16) (coe v17))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      du_inRegsN_908 (coe v2)
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v13))
                   (coe
                      du_namesToRegs_1254 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                      (coe v7) (coe (0 :: Integer)) (coe v13))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v5)))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                      (coe
                         du_retOut_1562 (coe v2) (coe v5) (coe v7) (coe (0 :: Integer))
                         (coe v13))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3620 (coe v6)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3626))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v11)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litC
d_litC_1782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litC_1782 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
            (coe du_once_1694 (coe v8) (coe v12))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe
               d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v12)
                  (coe v13))))
         (coe
            du_jumpTo_1134 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v7) (coe v9) (coe v10) (coe v14) (coe v15)))
      (coe v11)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.seqC
d_seqC_1784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seqC_1784 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = let v14
          = coe
              du_consT_1686
              (coe
                 d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v12))
              (coe
                 d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe v13)) in
    coe
      (case coe v12 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v15 v16 v17
           -> case coe v13 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v18 v19
                  -> case coe v18 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v20 v21 v22
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 du_fuse'63'_1706 (coe v2) (coe v3) (coe v7) (coe v8) (coe v15)
                                 (coe v16) (coe v20) (coe v21))
                              (coe
                                 d_fuseC_1800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v20) (coe v21) (coe v22) (coe v19) (coe v13)
                                 (coe
                                    d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8)
                                    (coe
                                       du_atH_1698 (coe v15)
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788
                                          (coe du_gp_966 (coe v7) (coe v16)) (coe v17)))
                                    (coe
                                       du_spillFor_1292 (coe v3) (coe v20)
                                       (coe
                                          du_litsM_1320
                                          (coe
                                             du_atH_1698 (coe v15)
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788
                                                (coe du_gp_966 (coe v7) (coe v16)) (coe v17)))
                                          (coe v21)))
                                    (coe v21)))
                              (coe
                                 du_consT_1686
                                 (coe
                                    d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v12))
                                 (coe
                                    d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v13)))
                       _ -> coe v14
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v18 v19 v20 v21 v22
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v15) (coe v18))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_once_1694 (coe v8) (coe v15))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe du_inReg_962 (coe v2) (coe v7) (coe v16))
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_920
                                   (coe v3)))))
                       (coe
                          du_brtK_1584 (coe v4) (coe v10) (coe v11)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             (\ v23 v24 ->
                                coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616
                                     (coe
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'mem_842
                                        (coe du_gp_966 (coe v7) (coe v16)) (coe v17))
                                     (coe v23) (coe v24))))
                          (coe v19) (coe v21)
                          (coe
                             du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                             (coe v7) (coe v9) (coe v19) (coe v20))
                          (coe
                             du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                             (coe v7) (coe v9) (coe v21) (coe v22)))
                       (coe
                          du_consT_1686
                          (coe
                             d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v12))
                          (coe
                             d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)))
                _ -> coe v14
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v15 v16 v17
           -> case coe v15 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> case coe v17 of
                       _ | coe geqInt (coe v17) (coe (0 :: Integer)) ->
                           case coe v13 of
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v18 v19
                               -> case coe v18 of
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v20 v21 v22
                                      -> coe
                                           du_orC_1678
                                           (coe
                                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                              (coe
                                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                 (coe du_once_1694 (coe v8) (coe v16))
                                                 (coe
                                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326
                                                       v16 v21)
                                                    (coe
                                                       ltInt (coe v17)
                                                       (coe (2147483648 :: Integer)))))
                                              (coe
                                                 d_litM_1796 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v9) (coe v10) (coe v11)
                                                 (coe
                                                    du_atH_1698 (coe v16)
                                                    (coe
                                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                       (coe v17)))
                                                 (coe v20) (coe v21) (coe v22) (coe v19))
                                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                                           (coe
                                              du_consT_1686
                                              (coe
                                                 d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v12))
                                              (coe
                                                 d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v9) (coe v10) (coe v11) (coe v13)))
                                    _ -> coe v14
                             _ -> coe v14
                       _ -> coe v14
                _ -> coe v14
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v15 v16
           -> case coe v13 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v17 v18 v19 v20 v21
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v15) (coe v17))
                       (coe
                          d_litC_1782 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                          (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v15)
                          (coe v16) (coe du_pickL_1770 (coe v16) (coe v18) (coe v20))
                          (coe du_pickL_1770 (coe v16) (coe v19) (coe v21)))
                       (coe
                          du_consT_1686
                          (coe
                             d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v12))
                          (coe
                             d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)))
                _ -> coe v14
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v15 v16 v17
           -> case coe v17 of
                (:) v18 v19
                  -> case coe v19 of
                       []
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v20 v21
                                -> case coe v20 of
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v22 v23
                                       -> coe
                                            du_orC_1678
                                            (coe
                                               du_orM_1726
                                               (coe
                                                  d_casedM_1790 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11)
                                                  (\ v24 -> coe du_noMem_1422) (coe v15) (coe v16)
                                                  (coe v18) (coe v22) (coe v23) (coe v21))
                                               (coe
                                                  d_tagM_1792 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11)
                                                  (\ v24 -> coe du_noMem_1422) (coe v16) (coe v22)
                                                  (coe v21)
                                                  (coe
                                                     du_tagS_1756 (coe v2) (coe v7) (coe v8)
                                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                                     (coe v15) (coe v18) (coe v22) (coe v23))))
                                            (coe
                                               du_consT_1686
                                               (coe
                                                  d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v12))
                                               (coe
                                                  d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v13)))
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v22 v23
                                       -> coe
                                            du_orC_1678
                                            (coe
                                               d_tagM_1792 (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                               (coe v10) (coe v11) (\ v24 -> coe du_noMem_1422)
                                               (coe v16) (coe v22) (coe v21)
                                               (coe
                                                  du_tagS_1756 (coe v2) (coe v7) (coe v8)
                                                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                                  (coe v15) (coe v18) (coe v22) (coe v23)))
                                            (coe
                                               du_consT_1686
                                               (coe
                                                  d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v12))
                                               (coe
                                                  d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v13)))
                                     _ -> coe v14
                              _ -> coe v14
                       _ -> coe v14
                _ -> coe v14
         _ -> coe v14)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpM
d_cmpM_1786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cmpM_1786 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20 v21 v22
  = coe
      du_cmpC_1788 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v7) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe eqInt (coe v15) (coe v17))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe eqInt (coe v16) (coe v18))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe du_once_1694 (coe v8) (coe v15))
                  (coe du_once_1694 (coe v8) (coe v16)))))
         (coe
            du_cmpOfE_1662
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_sem_118
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v13))))
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      (coe
         d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v12) (coe du_spillRegs_1290)
         (coe v14))
      (coe v19) (coe v20) (coe v21) (coe v22)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpC
d_cmpC_1788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cmpC_1788 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = du_cmpC_1788
      v0 v1 v2 v3 v4 v5 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17
du_cmpC_1788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cmpC_1788 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = let v16 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v10 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
           -> case coe v11 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                  -> case coe v18 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                         -> case coe v20 of
                              (:) v21 v22
                                -> case coe v21 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v23
                                       -> case coe v22 of
                                            (:) v24 v25
                                              -> case coe v25 of
                                                   []
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             du_brtK_1584 (coe v4) (coe v8) (coe v9)
                                                             (coe v19)
                                                             (coe
                                                                du_brc_1666 (coe v17) (coe v23)
                                                                (coe v24))
                                                             (coe v12) (coe v14)
                                                             (coe
                                                                du_movesTo_1120 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v5) (coe v6)
                                                                (coe v7) (coe v12) (coe v13))
                                                             (coe
                                                                du_movesTo_1120 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v5) (coe v6)
                                                                (coe v7) (coe v14) (coe v15)))
                                                   _ -> coe v16
                                            _ -> coe v16
                                     _ -> coe v16
                              _ -> coe v16
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v16
         _ -> coe v16)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.casedM
d_casedM_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_casedM_1790 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18
  = let v19 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v18 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v20 v21 v22 v23 v24
           -> coe
                d_cmpM_1786 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v20)
                (coe v21) (coe v22) (coe v23) (coe v24)
         _ -> coe v19)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagM
d_tagM_1792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tagM_1792 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = case coe v16 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
        -> coe
             d_tagR_1794 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v17)
             (coe v13) (coe v14) (coe v15)
             (coe
                d_regO_1716 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v12) (coe v17) (coe v13))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagR
d_tagR_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tagR_1794 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = case coe v16 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                du_consT_1686
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_vopReg_1424 (coe v2) (coe v5) (coe v7) (coe v12) (coe v13)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v14)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                      (coe v16))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_852
                            (coe du_gp_966 (coe v7) (coe v14))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v15)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litM
d_litM_1796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litM_1796 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = let v17
          = d_regM_1798
              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13) (coe v14)
              (coe v15) (coe v16)
              (coe
                 d_regO_1716 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v12) (coe v13) (coe v14)) in
    coe
      (case coe v15 of
         (:) v18 v19
           -> case coe v19 of
                []
                  -> case coe v16 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v20 v21
                         -> case coe v20 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v22 v23
                                -> coe
                                     du_orM_1726
                                     (coe
                                        d_casedM_1790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v12) (coe v13) (coe v14) (coe v18) (coe v22)
                                        (coe v23) (coe v21))
                                     (coe
                                        du_orM_1726
                                        (coe
                                           d_tagM_1792 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                           (coe v11) (coe v12) (coe v14) (coe v22) (coe v21)
                                           (coe
                                              du_tagS_1756 (coe v2) (coe v7) (coe v8)
                                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                              (coe v13) (coe v18) (coe v22) (coe v23)))
                                        (coe
                                           d_regM_1798 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                           (coe v11) (coe v13) (coe v14) (coe v15) (coe v16)
                                           (coe
                                              d_regO_1716 (coe v0) (coe v1) (coe v2) (coe v3)
                                              (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v12)
                                              (coe v13) (coe v14))))
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v22 v23
                                -> coe
                                     du_orM_1726
                                     (coe
                                        d_tagM_1792 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v12) (coe v14) (coe v22) (coe v21)
                                        (coe
                                           du_tagS_1756 (coe v2) (coe v7) (coe v8)
                                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v13)
                                           (coe v18) (coe v22) (coe v23)))
                                     (coe
                                        d_regM_1798 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v13) (coe v14) (coe v15) (coe v16)
                                        (coe
                                           d_regO_1716 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v12) (coe v13)
                                           (coe v14)))
                              _ -> coe v17
                       _ -> coe v17
                _ -> coe v17
         _ -> coe v17)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regM
d_regM_1798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_regM_1798 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = let v17 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v14 of
         (:) v18 v19
           -> case coe v19 of
                []
                  -> case coe v16 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v20
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 du_consT_1686
                                 (coe
                                    du_vopReg_1424 (coe v2) (coe v5) (coe v7) (coe v12) (coe v13)
                                    (coe v14) (coe v16))
                                 (coe
                                    d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v15)))
                       _ -> coe v17
                _ -> coe v17
         _ -> coe v17)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fuseC
d_fuseC_1800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fuseC_1800 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18
  = let v19
          = coe
              du_consT_1686
              (coe
                 d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v12))
              (coe
                 d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe v17)) in
    coe
      (case coe v15 of
         (:) v20 v21
           -> case coe v21 of
                []
                  -> case coe v18 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v22
                         -> coe
                              du_consT_1686
                              (coe
                                 du_vopReg_1424 (coe v2) (coe v5) (coe v7) (coe v13) (coe v14)
                                 (coe v15) (coe v18))
                              (coe
                                 d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v16))
                       _ -> coe v19
                _ -> coe v19
         _ -> coe v19)
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.paramsAt
d_paramsAt_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_paramsAt_2304 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_paramsAt_2304 v9 v10
du_paramsAt_2304 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_paramsAt_2304 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_2304 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.blocksC
d_blocksC_2318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_blocksC_2318 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      [] -> coe v12
      (:) v13 v14
        -> coe
             du_blockStep_2340 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v14)
             (coe
                d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe addInt (coe (1 :: Integer)) (coe v10)) (coe v11)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v13)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun._.blockStep
d_blockStep_2340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_blockStep_2340 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
                 v14 v15 v16 v17
  = du_blockStep_2340 v0 v1 v2 v3 v4 v5 v6 v7 v8 v14 v15 v16 v17
du_blockStep_2340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_blockStep_2340 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3610
                   (coe du_lab_1028 (coe v4) (coe v10))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v13)
                (coe
                   d_blocksC_2318 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                   (coe addInt (coe (1 :: Integer)) (coe v10)) (coe v14) (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bodyC
d_bodyC_2352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bodyC_2352 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_bodyB_2370 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v9))
      (coe
         du_paramsAt_2304
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v9)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v9))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun._.bodyE
d_bodyE_2360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bodyE_2360 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12
  = du_bodyE_2360 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12
du_bodyE_2360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bodyE_2360 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
             (coe
                d_blocksC_2318 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe (0 :: Integer))
                (coe v13) (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun._.bodyB
d_bodyB_2370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bodyB_2370 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12
  = du_bodyB_2370 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12
du_bodyB_2370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bodyB_2370 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_bodyE_2360 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v10) (coe v9)
      (coe
         d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v10) (coe (0 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v9) (coe v11))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.paramsIn
d_paramsIn_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_paramsIn_2378 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_paramsIn_2378 v2 v5 v7 v9 v10
du_paramsIn_2378 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_paramsIn_2378 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_into_996 (coe v0) (coe v1) (coe v2) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3))))
             (coe
                du_paramsIn_2378 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.bufOf
d_bufOf_2388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_2388 ~v0 ~v1 ~v2 ~v3 v4 = du_bufOf_2388 v4
du_bufOf_2388 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_2388 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_862 (coe v0)))
-- Once.LinCore.VCode.Compile.Emit.Emit.colA
d_colA_2392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_colA_2392 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_colA_2392 v4 v5
du_colA_2392 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
du_colA_2392 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Emit.Emit.litAt
d_litAt_2398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
d_litAt_2398 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_litAt_2398 v4 v5 v6 v7
du_litAt_2398 ::
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
du_litAt_2398 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> case coe v3 of
             0 -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe (coe du_litAt_2398 (coe v0) (coe v1) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.slots
d_slots_2424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (Integer -> Bool) -> [Integer] -> Integer
d_slots_2424 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_slots_2424 v4 v5
du_slots_2424 :: (Integer -> Bool) -> [Integer] -> Integer
du_slots_2424 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_slots_2424 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0 v2)
                (coe (0 :: Integer)) (coe (1 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.Emit.placed
d_placed_2434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
d_placed_2434 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7
  = du_placed_2434 v3 v4 v5 v6 v7
du_placed_2434 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
du_placed_2434 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe du_slots_2424 (coe v1) (coe v4))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_936 v0
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v2))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v2))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)) v3)
         (coe (0 :: Integer)) (coe (2 :: Integer)))
-- Once.LinCore.VCode.Compile.Emit.Emit.brNext
d_brNext_2444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_brNext_2444 ~v0 ~v1 ~v2 ~v3 v4 = du_brNext_2444 v4
du_brNext_2444 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_brNext_2444 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v4 v5
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.quietL
d_quietL_2462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quietL_2462 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_quietL_2462 v3 v4 v5 v6 v7 v8 v9
du_quietL_2462 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quietL_2462 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
           -> case coe v8 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v9 v10 v11
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> case coe v11 of
                              _ | coe geqInt (coe v11) (coe (0 :: Integer)) ->
                                  coe
                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                    (coe
                                       eqInt (coe du_countN_898 (coe v10) (coe v1))
                                       (coe (1 :: Integer)))
                                    (coe
                                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326
                                          v10 v5)
                                       (coe
                                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                          (coe ltInt (coe v11) (coe (2147483648 :: Integer)))
                                          (coe
                                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                             (coe
                                                MAlonzo.Code.Data.Bool.Base.d_not_22
                                                (coe du_brNext_2444 (coe v6)))
                                             (coe
                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_922
                                                   (coe v0))
                                                (coe
                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                   (coe
                                                      du_regSigL_414 (coe v0) (coe v4)
                                                      (coe
                                                         du_litAt_2398 (coe v10) (coe v11)
                                                         (coe v5)))
                                                   (coe
                                                      du_placed_2434 (coe v0)
                                                      (coe
                                                         (\ v12 ->
                                                            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                                              (coe eqInt (coe v12) (coe v10))
                                                              (coe v2 v12)))
                                                      (coe v4)
                                                      (coe
                                                         du_litAt_2398 (coe v10) (coe v11) (coe v5))
                                                      (coe v5)))))))
                              _ -> coe v7
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.Emit.Emit.quiet
d_quiet_2492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quiet_2492 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7
  = du_quiet_2492 v3 v4 v5 v6 v7
du_quiet_2492 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quiet_2492 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v8 v9 v10
                  -> case coe v10 of
                       (:) v11 v12
                         -> case coe v12 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe du_regSig_410 (coe v0) (coe v8))
                                        (coe
                                           du_placed_2434 (coe v0) (coe v2) (coe v8)
                                           (coe
                                              (\ v13 ->
                                                 coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                                           (coe v9)))
                                     (coe
                                        du_quietL_2462 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                                        (coe v9) (coe v7))
                              _ -> coe v5
                       _ -> coe v5
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Emit.Emit.frameless
d_frameless_2518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_frameless_2518 ~v0 ~v1 ~v2 ~v3 v4 = du_frameless_2518 v4
du_frameless_2518 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_frameless_2518 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v1
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3706
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3712 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3622 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.pushesV
d_pushesV_2520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesV_2520 ~v0 ~v1 ~v2 ~v3 v4 = du_pushesV_2520 v4
du_pushesV_2520 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesV_2520 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_pushesV_2520 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v5
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v5 v6
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v5
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.Emit.pushesF
d_pushesF_2550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_pushesF_2550 ~v0 ~v1 ~v2 ~v3 v4 = du_pushesF_2550 v4
du_pushesF_2550 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_pushesF_2550 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe du_pushesV_2520)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v1 ->
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))))
-- Once.LinCore.VCode.Compile.Emit.Emit.saveIf
d_saveIf_2554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_saveIf_2554 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_saveIf_2554 v4 v5
du_saveIf_2554 ::
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_saveIf_2554 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 (coe v1)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.Kind
d_Kind_2574 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.Loc
d_Loc_2576 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.allM
d_allM_2578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allM_2578 ~v0 ~v1 ~v2 ~v3 ~v4 = du_allM_2578
du_allM_2578 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_allM_2578 = coe du_allM_612
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.argsInRegs
d_argsInRegs_2580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Bool
d_argsInRegs_2580 ~v0 ~v1 v2 ~v3 ~v4 = du_argsInRegs_2580 v2
du_argsInRegs_2580 :: Integer -> Integer -> Bool
du_argsInRegs_2580 v0 = coe du_argsInRegs_912 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.backL
d_backL_2582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
d_backL_2582 ~v0 ~v1 ~v2 ~v3 ~v4 = du_backL_2582
du_backL_2582 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
du_backL_2582 = coe du_backL_590
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.brNext
d_brNext_2584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_brNext_2584 ~v0 ~v1 ~v2 ~v3 ~v4 = du_brNext_2584
du_brNext_2584 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_brNext_2584 = coe du_brNext_2444
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.bufI
d_bufI_2586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_2586 ~v0 ~v1 ~v2 ~v3 ~v4 = du_bufI_2586
du_bufI_2586 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_bufI_2586 = coe du_bufI_796
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.bufOf
d_bufOf_2588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_2588 ~v0 ~v1 ~v2 ~v3 ~v4 = du_bufOf_2588
du_bufOf_2588 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_2588 = coe du_bufOf_2388
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.colA
d_colA_2590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_colA_2590 ~v0 ~v1 ~v2 ~v3 ~v4 = du_colA_2590
du_colA_2590 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
du_colA_2590 = coe du_colA_2392
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.countN
d_countN_2592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> [Integer] -> Integer
d_countN_2592 ~v0 ~v1 ~v2 ~v3 ~v4 = du_countN_2592
du_countN_2592 :: Integer -> [Integer] -> Integer
du_countN_2592 = coe du_countN_898
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.eqLoc
d_eqLoc_2594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> T_Loc_420 -> Bool
d_eqLoc_2594 ~v0 ~v1 ~v2 ~v3 ~v4 = du_eqLoc_2594
du_eqLoc_2594 :: T_Loc_420 -> T_Loc_420 -> Bool
du_eqLoc_2594 = coe du_eqLoc_428
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.frameless
d_frameless_2596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_frameless_2596 ~v0 ~v1 ~v2 ~v3 ~v4 = du_frameless_2596
du_frameless_2596 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_frameless_2596 = coe du_frameless_2518
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.inMs
d_inMs_2598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
d_inMs_2598 ~v0 ~v1 ~v2 ~v3 ~v4 = du_inMs_2598
du_inMs_2598 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
du_inMs_2598 = coe du_inMs_650
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.inRegsN
d_inRegsN_2600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Bool
d_inRegsN_2600 ~v0 ~v1 v2 ~v3 ~v4 = du_inRegsN_2600 v2
du_inRegsN_2600 :: Integer -> Integer -> Bool
du_inRegsN_2600 v0 = coe du_inRegsN_908 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.inlOp
d_inlOp_2602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inlOp_2602 ~v0 ~v1 ~v2 v3 ~v4 = du_inlOp_2602 v3
du_inlOp_2602 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inlOp_2602 v0 = coe du_inlOp_380 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.isLo
d_isLo_2604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> Bool
d_isLo_2604 ~v0 ~v1 ~v2 ~v3 ~v4 = du_isLo_2604
du_isLo_2604 :: T_Loc_420 -> Bool
du_isLo_2604 = coe du_isLo_656
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.kind
d_kind_2612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
d_kind_2612 ~v0 ~v1 ~v2 ~v3 ~v4 = du_kind_2612
du_kind_2612 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
du_kind_2612 v0 v1 = coe du_kind_394 v1
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.litAt
d_litAt_2614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
d_litAt_2614 ~v0 ~v1 ~v2 ~v3 ~v4 = du_litAt_2614
du_litAt_2614 ::
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
du_litAt_2614 = coe du_litAt_2398
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.loOK
d_loOK_2618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_loOK_2618 ~v0 ~v1 ~v2 ~v3 ~v4 = du_loOK_2618
du_loOK_2618 ::
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_loOK_2618 = coe du_loOK_658
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.maxN
d_maxN_2624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] -> Integer
d_maxN_2624 ~v0 ~v1 ~v2 ~v3 ~v4 = du_maxN_2624
du_maxN_2624 :: [Integer] -> Integer
du_maxN_2624 = coe du_maxN_678
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.moveL
d_moveL_2626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_moveL_2626 ~v0 ~v1 ~v2 ~v3 ~v4 = du_moveL_2626
du_moveL_2626 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_moveL_2626 = coe du_moveL_474
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.movesL
d_movesL_2628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesL_2628 ~v0 ~v1 ~v2 ~v3 ~v4 = du_movesL_2628
du_movesL_2628 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesL_2628 = coe du_movesL_576
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.namesI
d_namesI_2630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_namesI_2630 ~v0 ~v1 ~v2 ~v3 ~v4 = du_namesI_2630
du_namesI_2630 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_namesI_2630 = coe du_namesI_684
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pairStep
d_pairStep_2632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairStep_2632 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pairStep_2632
du_pairStep_2632 ::
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairStep_2632 = coe du_pairStep_466
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pick
d_pick_2634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick_2634 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pick_2634
du_pick_2634 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick_2634 = coe du_pick_510
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.placed
d_placed_2636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
d_placed_2636 ~v0 ~v1 ~v2 v3 ~v4 = du_placed_2636 v3
du_placed_2636 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
du_placed_2636 v0 = coe du_placed_2434 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pmGo
d_pmGo_2638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmGo_2638 v0 v1 v2 v3 ~v4 = du_pmGo_2638 v0 v1 v2 v3
du_pmGo_2638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pmGo_2638 v0 v1 v2 v3
  = coe d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pmOK
d_pmOK_2640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_pmOK_2640 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pmOK_2640
du_pmOK_2640 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_pmOK_2640 = coe du_pmOK_664
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pmSeq
d_pmSeq_2642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmSeq_2642 v0 v1 v2 v3 ~v4 = du_pmSeq_2642 v0 v1 v2 v3
du_pmSeq_2642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pmSeq_2642 v0 v1 v2 v3
  = coe d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pmStep
d_pmStep_2644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmStep_2644 v0 v1 v2 v3 ~v4 = du_pmStep_2644 v0 v1 v2 v3
du_pmStep_2644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pmStep_2644 v0 v1 v2 v3
  = coe d_pmStep_536 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pureE
d_pureE_2646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_2646 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pureE_2646
du_pureE_2646 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_2646 v0 v1 = coe du_pureE_406 v1
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pushesF
d_pushesF_2648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_pushesF_2648 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pushesF_2648
du_pushesF_2648 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_pushesF_2648 = coe du_pushesF_2550
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.pushesV
d_pushesV_2650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesV_2650 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pushesV_2650
du_pushesV_2650 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesV_2650 = coe du_pushesV_2520
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.quiet
d_quiet_2652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quiet_2652 ~v0 ~v1 ~v2 v3 ~v4 = du_quiet_2652 v3
du_quiet_2652 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quiet_2652 v0 = coe du_quiet_2492 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.quietL
d_quietL_2654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quietL_2654 ~v0 ~v1 ~v2 v3 ~v4 = du_quietL_2654 v3
du_quietL_2654 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quietL_2654 v0 = coe du_quietL_2462 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.rdOK
d_rdOK_2656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_rdOK_2656 ~v0 ~v1 ~v2 ~v3 ~v4 = du_rdOK_2656
du_rdOK_2656 ::
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_rdOK_2656 = coe du_rdOK_632
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.readBy
d_readBy_2658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readBy_2658 ~v0 ~v1 ~v2 ~v3 ~v4 = du_readBy_2658
du_readBy_2658 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_readBy_2658 = coe du_readBy_500
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.redirect
d_redirect_2660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_redirect_2660 ~v0 ~v1 ~v2 ~v3 ~v4 = du_redirect_2660
du_redirect_2660 ::
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_redirect_2660 = coe du_redirect_524
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.regK
d_regK_2662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Kind_384 -> Bool
d_regK_2662 ~v0 ~v1 ~v2 ~v3 ~v4 = du_regK_2662
du_regK_2662 :: T_Kind_384 -> Bool
du_regK_2662 = coe du_regK_408
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.regSig
d_regSig_2664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_regSig_2664 ~v0 ~v1 ~v2 v3 ~v4 = du_regSig_2664 v3
du_regSig_2664 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_regSig_2664 v0 = coe du_regSig_410 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.regSigL
d_regSigL_2666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
d_regSigL_2666 ~v0 ~v1 ~v2 v3 ~v4 = du_regSigL_2666 v3
du_regSigL_2666 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
du_regSigL_2666 v0 = coe du_regSigL_414 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.retsC
d_retsC_2668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_2668 ~v0 ~v1 ~v2 ~v3 ~v4 = du_retsC_2668
du_retsC_2668 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_2668 = coe du_retsC_916
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.retsF
d_retsF_2670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_2670 ~v0 ~v1 ~v2 ~v3 ~v4 = du_retsF_2670
du_retsF_2670 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_2670 = coe du_retsF_938
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.saveIf
d_saveIf_2672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_saveIf_2672 ~v0 ~v1 ~v2 ~v3 ~v4 = du_saveIf_2672
du_saveIf_2672 ::
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_saveIf_2672 = coe du_saveIf_2554
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.sizeBs
d_sizeBs_2674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_2674 ~v0 ~v1 ~v2 ~v3 ~v4 = du_sizeBs_2674
du_sizeBs_2674 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_2674 = coe du_sizeBs_850
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.sizeC
d_sizeC_2676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_2676 ~v0 ~v1 ~v2 ~v3 ~v4 = du_sizeC_2676
du_sizeC_2676 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_2676 = coe du_sizeC_826
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.sizeF
d_sizeF_2678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_2678 ~v0 ~v1 ~v2 ~v3 ~v4 = du_sizeF_2678
du_sizeF_2678 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_2678 = coe du_sizeF_862
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.slots
d_slots_2680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) -> [Integer] -> Integer
d_slots_2680 ~v0 ~v1 ~v2 ~v3 ~v4 = du_slots_2680
du_slots_2680 :: (Integer -> Bool) -> [Integer] -> Integer
du_slots_2680 = coe du_slots_2424
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.srcOf
d_srcOf_2682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_srcOf_2682 ~v0 ~v1 ~v2 ~v3 ~v4 = du_srcOf_2682
du_srcOf_2682 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_srcOf_2682 = coe du_srcOf_622
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.stepB
d_stepB_2684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
d_stepB_2684 ~v0 ~v1 ~v2 ~v3 ~v4 = du_stepB_2684
du_stepB_2684 :: T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
du_stepB_2684 = coe du_stepB_582
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.tgtOf
d_tgtOf_2686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_tgtOf_2686 ~v0 ~v1 ~v2 ~v3 ~v4 = du_tgtOf_2686
du_tgtOf_2686 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_tgtOf_2686 = coe du_tgtOf_602
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.tmpL
d_tmpL_2688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
d_tmpL_2688 ~v0 ~v1 ~v2 ~v3 ~v4 = du_tmpL_2688
du_tmpL_2688 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
du_tmpL_2688 = coe du_tmpL_454
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.usesC
d_usesC_2690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesC_2690 ~v0 ~v1 ~v2 ~v3 ~v4 = du_usesC_2690
du_usesC_2690 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesC_2690 = coe du_usesC_868
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.usesF
d_usesF_2692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_usesF_2692 ~v0 ~v1 ~v2 ~v3 ~v4 = du_usesF_2692
du_usesF_2692 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_usesF_2692 = coe du_usesF_890
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.wordsB
d_wordsB_2694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsB_2694 ~v0 ~v1 ~v2 ~v3 ~v4 = du_wordsB_2694
du_wordsB_2694 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsB_2694 = coe du_wordsB_398
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.Mem′
d_Mem'8242'_2698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> [Integer] -> ()
d_Mem'8242'_2698 = erased
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.ansC
d_ansC_2700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_ansC_2700 ~v0 ~v1 ~v2 ~v3 ~v4 = du_ansC_2700
du_ansC_2700 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_ansC_2700 v0 v1 v2 v3 v4 v5 v6 = coe du_ansC_1152 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.areaIf
d_areaIf_2702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_areaIf_2702 ~v0 ~v1 ~v2 ~v3 ~v4 = du_areaIf_2702
du_areaIf_2702 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_areaIf_2702 v0 v1 v2 v3 v4 v5 = coe du_areaIf_1176 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.argC
d_argC_2704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_argC_2704 ~v0 ~v1 v2 ~v3 ~v4 = du_argC_2704 v2
du_argC_2704 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_argC_2704 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_argC_1144 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.atH
d_atH_2706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_atH_2706 ~v0 ~v1 ~v2 ~v3 ~v4 = du_atH_2706
du_atH_2706 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_atH_2706 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_atH_1698 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.base
d_base_2708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_2708 ~v0 ~v1 v2 ~v3 ~v4 = du_base_2708 v2
du_base_2708 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_2708 v0 v1 v2 v3 v4 v5 v6
  = coe du_base_1024 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.blocksC
d_blocksC_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_blocksC_2710 v0 v1 v2 v3 ~v4 = du_blocksC_2710 v0 v1 v2 v3
du_blocksC_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_blocksC_2710 v0 v1 v2 v3
  = coe d_blocksC_2318 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.bodyC
d_bodyC_2712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bodyC_2712 v0 v1 v2 v3 ~v4 = du_bodyC_2712 v0 v1 v2 v3
du_bodyC_2712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bodyC_2712 v0 v1 v2 v3
  = coe d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.br
d_br_2714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_br_2714 ~v0 ~v1 v2 ~v3 ~v4 = du_br_2714 v2
du_br_2714 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_br_2714 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_br_1576 (coe v0) v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.brc
d_brc_2716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_brc_2716 ~v0 ~v1 ~v2 ~v3 ~v4 = du_brc_2716
du_brc_2716 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_brc_2716 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe du_brc_1666 v5 v6 v7 v8 v9
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.brtC
d_brtC_2718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtC_2718 ~v0 ~v1 v2 ~v3 ~v4 = du_brtC_2718 v2
du_brtC_2718 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtC_2718 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_brtC_1650 (coe v0) v1 v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.brtK
d_brtK_2720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtK_2720 ~v0 ~v1 ~v2 ~v3 ~v4 = du_brtK_2720
du_brtK_2720 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtK_2720 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe du_brtK_1584 v0 v5 v6 v7 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.bufMoves
d_bufMoves_2722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bufMoves_2722 ~v0 ~v1 v2 ~v3 ~v4 = du_bufMoves_2722 v2
du_bufMoves_2722 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bufMoves_2722 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_bufMoves_1106 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.bufPairs
d_bufPairs_2724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bufPairs_2724 ~v0 ~v1 ~v2 ~v3 ~v4 = du_bufPairs_2724
du_bufPairs_2724 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bufPairs_2724 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_bufPairs_1222 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.bufToRegs
d_bufToRegs_2726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_bufToRegs_2726 ~v0 ~v1 ~v2 ~v3 ~v4 = du_bufToRegs_2726
du_bufToRegs_2726 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_bufToRegs_2726 v0 v1 v2 v3 v4 v5 v6
  = coe du_bufToRegs_1240 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.callArea
d_callArea_2728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callArea_2728 ~v0 ~v1 v2 ~v3 ~v4 = du_callArea_2728 v2
du_callArea_2728 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callArea_2728 v0 v1 v2 v3 v4 v5 v6
  = coe du_callArea_1178 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.callBack
d_callBack_2730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callBack_2730 v0 v1 v2 v3 ~v4 = du_callBack_2730 v0 v1 v2 v3
du_callBack_2730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callBack_2730 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe du_callBack_1272 (coe v0) (coe v1) (coe v2) (coe v3) v5 v7 v9
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.callPass
d_callPass_2732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_callPass_2732 v0 v1 v2 v3 ~v4 = du_callPass_2732 v0 v1 v2 v3
du_callPass_2732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_callPass_2732 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_callPass_1266 (coe v0) (coe v1) (coe v2) (coe v3) v5 v7 v9 v10
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.casedM
d_casedM_2734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_casedM_2734 v0 v1 v2 v3 ~v4 = du_casedM_2734 v0 v1 v2 v3
du_casedM_2734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_casedM_2734 v0 v1 v2 v3
  = coe d_casedM_1790 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.cmpC
d_cmpC_2736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cmpC_2736 v0 v1 v2 v3 ~v4 = du_cmpC_2736 v0 v1 v2 v3
du_cmpC_2736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cmpC_2736 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17
  = coe
      du_cmpC_1788 (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v7 v9 v10
      v11 v12 v13 v14 v15 v16 v17
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.cmpM
d_cmpM_2738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cmpM_2738 v0 v1 v2 v3 ~v4 = du_cmpM_2738 v0 v1 v2 v3
du_cmpM_2738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cmpM_2738 v0 v1 v2 v3
  = coe d_cmpM_1786 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.cmpOfE
d_cmpOfE_2740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
d_cmpOfE_2740 ~v0 ~v1 ~v2 ~v3 ~v4 = du_cmpOfE_2740
du_cmpOfE_2740 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_cmpOfE_2740 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_cmpOfE_1662 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.codeC
d_codeC_2742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_2742 v0 v1 v2 v3 ~v4 = du_codeC_2742 v0 v1 v2 v3
du_codeC_2742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_codeC_2742 v0 v1 v2 v3
  = coe d_codeC_1780 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.consR
d_consR_2744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_2744 ~v0 ~v1 ~v2 ~v3 ~v4 = du_consR_2744
du_consR_2744 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_2744 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_consR_1298 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.consT
d_consT_2746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consT_2746 ~v0 ~v1 ~v2 ~v3 ~v4 = du_consT_2746
du_consT_2746 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consT_2746 v0 v1 v2 v3 v4 v5 v6 = coe du_consT_1686 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.differ
d_differ_2748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_2748 ~v0 ~v1 v2 ~v3 ~v4 = du_differ_2748 v2
du_differ_2748 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_2748 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_differ_1088 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.dropSame
d_dropSame_2750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_dropSame_2750 ~v0 ~v1 ~v2 ~v3 ~v4 = du_dropSame_2750
du_dropSame_2750 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_dropSame_2750 v0 v1 v2 v3 v4 v5 = coe du_dropSame_1202 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.flipS
d_flipS_2752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_flipS_2752 ~v0 ~v1 ~v2 ~v3 ~v4 = du_flipS_2752
du_flipS_2752 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_flipS_2752 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_flipS_1734 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.fromBuf
d_fromBuf_2754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_fromBuf_2754 ~v0 ~v1 v2 ~v3 ~v4 = du_fromBuf_2754 v2
du_fromBuf_2754 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_fromBuf_2754 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromBuf_1042 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.fromRegsP
d_fromRegsP_2756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_fromRegsP_2756 ~v0 ~v1 v2 ~v3 ~v4 = du_fromRegsP_2756 v2
du_fromRegsP_2756 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_fromRegsP_2756 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromRegsP_1192 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.fromSlot
d_fromSlot_2758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_fromSlot_2758 ~v0 ~v1 v2 ~v3 ~v4 = du_fromSlot_2758 v2
du_fromSlot_2758 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_fromSlot_2758 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromSlot_1018 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.fuse?
d_fuse'63'_2760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
d_fuse'63'_2760 ~v0 ~v1 v2 v3 ~v4 = du_fuse'63'_2760 v2 v3
du_fuse'63'_2760 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
du_fuse'63'_2760 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe du_fuse'63'_1706 (coe v0) (coe v1) v5 v6 v7 v8 v9 v10
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.fuseC
d_fuseC_2762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fuseC_2762 v0 v1 v2 v3 ~v4 = du_fuseC_2762 v0 v1 v2 v3
du_fuseC_2762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fuseC_2762 v0 v1 v2 v3
  = coe d_fuseC_1800 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.get
d_get_2764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_get_2764 ~v0 ~v1 v2 ~v3 ~v4 = du_get_2764 v2
du_get_2764 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_get_2764 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_get_974 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.goto
d_goto_2766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_goto_2766 ~v0 ~v1 ~v2 ~v3 ~v4 = du_goto_2766
du_goto_2766 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_goto_2766 v0 v1 v2 v3 v4 v5 v6 = coe du_goto_1128 v0 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.gp
d_gp_2768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_2768 ~v0 ~v1 ~v2 ~v3 ~v4 = du_gp_2768
du_gp_2768 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_2768 v0 v1 v2 v3 v4 v5 = coe du_gp_966 v3 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.inReg
d_inReg_2770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_inReg_2770 ~v0 ~v1 v2 ~v3 ~v4 = du_inReg_2770 v2
du_inReg_2770 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
du_inReg_2770 v0 v1 v2 v3 v4 v5 v6
  = coe du_inReg_962 (coe v0) v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.insC
d_insC_2772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_insC_2772 v0 v1 v2 v3 ~v4 = du_insC_2772 v0 v1 v2 v3
du_insC_2772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_insC_2772 v0 v1 v2 v3
  = coe d_insC_1442 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.into
d_into_2774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_into_2774 ~v0 ~v1 v2 ~v3 ~v4 = du_into_2774 v2
du_into_2774 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_into_2774 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_into_996 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.jumpTo
d_jumpTo_2776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_jumpTo_2776 v0 v1 v2 v3 ~v4 = du_jumpTo_2776 v0 v1 v2 v3
du_jumpTo_2776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_jumpTo_2776 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_jumpTo_1134 (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v7 v9 v10
      v11 v12
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.lab
d_lab_2778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_2778 ~v0 ~v1 ~v2 ~v3 ~v4 = du_lab_2778
du_lab_2778 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_2778 v0 v1 v2 v3 v4 v5 = coe du_lab_1028 v0 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.ldOr
d_ldOr_2780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_ldOr_2780 ~v0 ~v1 v2 ~v3 ~v4 = du_ldOr_2780 v2
du_ldOr_2780 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_ldOr_2780 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_ldOr_986 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.litC
d_litC_2782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litC_2782 v0 v1 v2 v3 ~v4 = du_litC_2782 v0 v1 v2 v3
du_litC_2782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litC_2782 v0 v1 v2 v3
  = coe d_litC_1782 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.litInto
d_litInto_2784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_litInto_2784 ~v0 ~v1 v2 ~v3 ~v4 = du_litInto_2784 v2
du_litInto_2784 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_litInto_2784 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_litInto_1002 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.litM
d_litM_2786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litM_2786 v0 v1 v2 v3 ~v4 = du_litM_2786 v0 v1 v2 v3
du_litM_2786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litM_2786 v0 v1 v2 v3
  = coe d_litM_1796 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.litO
d_litO_2788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
d_litO_2788 ~v0 ~v1 ~v2 ~v3 ~v4 = du_litO_2788
du_litO_2788 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
du_litO_2788 v0 v1 v2 v3 v4 v5 = coe du_litO_1314 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.litsM
d_litsM_2790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
d_litsM_2790 ~v0 ~v1 ~v2 ~v3 ~v4 = du_litsM_2790
du_litsM_2790 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
du_litsM_2790 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_litsM_1320 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.locN
d_locN_2792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_locN_2792 ~v0 ~v1 v2 ~v3 ~v4 = du_locN_2792 v2
du_locN_2792 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
du_locN_2792 v0 v1 v2 v3 v4 v5 v6
  = coe du_locN_970 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.locOf
d_locOf_2794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
d_locOf_2794 ~v0 ~v1 v2 ~v3 ~v4 = du_locOf_2794 v2
du_locOf_2794 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
du_locOf_2794 v0 v1 v2 v3 v4 v5 v6
  = coe du_locOf_1052 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.movesChk
d_movesChk_2796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesChk_2796 ~v0 ~v1 v2 ~v3 ~v4 = du_movesChk_2796 v2
du_movesChk_2796 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesChk_2796 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_movesChk_1112 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.movesTo
d_movesTo_2798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_movesTo_2798 v0 v1 v2 v3 ~v4 = du_movesTo_2798 v0 v1 v2 v3
du_movesTo_2798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_movesTo_2798 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_movesTo_1120 (coe v0) (coe v1) (coe v2) (coe v3) v5 v7 v9 v10
      v11
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.namesToRegs
d_namesToRegs_2800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_namesToRegs_2800 v0 v1 v2 v3 ~v4
  = du_namesToRegs_2800 v0 v1 v2 v3
du_namesToRegs_2800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_namesToRegs_2800 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_namesToRegs_1254 (coe v0) (coe v1) (coe v2) (coe v3) v5 v7 v9
      v10
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.noMem
d_noMem_2802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_noMem_2802 ~v0 ~v1 ~v2 ~v3 ~v4 = du_noMem_2802
du_noMem_2802 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_noMem_2802 v0 v1 v2 v3 v4 v5 = coe du_noMem_1422
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.okO
d_okO_2804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
d_okO_2804 ~v0 ~v1 ~v2 v3 ~v4 = du_okO_2804 v3
du_okO_2804 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
du_okO_2804 v0 v1 v2 v3 v4 v5 v6 = coe du_okO_1340 (coe v0) v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.once
d_once_2806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_once_2806 ~v0 ~v1 ~v2 ~v3 ~v4 = du_once_2806
du_once_2806 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
du_once_2806 v0 v1 v2 v3 v4 v5 = coe du_once_1694 v4 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.opAt
d_opAt_2808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opAt_2808 v0 v1 v2 v3 ~v4 = du_opAt_2808 v0 v1 v2 v3
du_opAt_2808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opAt_2808 v0 v1 v2 v3
  = coe d_opAt_1354 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.opKn
d_opKn_2810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opKn_2810 v0 v1 v2 v3 ~v4 = du_opKn_2810 v0 v1 v2 v3
du_opKn_2810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opKn_2810 v0 v1 v2 v3
  = coe d_opKn_1356 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.opLd
d_opLd_2812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opLd_2812 v0 v1 v2 v3 ~v4 = du_opLd_2812 v0 v1 v2 v3
du_opLd_2812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opLd_2812 v0 v1 v2 v3
  = coe d_opLd_1358 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.opRegs
d_opRegs_2814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRegs_2814 v0 v1 v2 v3 ~v4 = du_opRegs_2814 v0 v1 v2 v3
du_opRegs_2814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRegs_2814 v0 v1 v2 v3
  = coe d_opRegs_1352 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.orC
d_orC_2816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_orC_2816 ~v0 ~v1 ~v2 ~v3 ~v4 = du_orC_2816
du_orC_2816 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_orC_2816 v0 v1 v2 v3 v4 v5 v6 = coe du_orC_1678 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.orM
d_orM_2818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_2818 ~v0 ~v1 ~v2 ~v3 ~v4 = du_orM_2818
du_orM_2818 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_2818 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_orM_1726 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.outC
d_outC_2820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_outC_2820 ~v0 ~v1 v2 ~v3 ~v4 = du_outC_2820 v2
du_outC_2820 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_outC_2820 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_outC_1160 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.pairsA
d_pairsA_2822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsA_2822 ~v0 ~v1 v2 ~v3 ~v4 = du_pairsA_2822 v2
du_pairsA_2822 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsA_2822 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_pairsA_1072 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.pairsL
d_pairsL_2824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsL_2824 ~v0 ~v1 v2 ~v3 ~v4 = du_pairsL_2824 v2
du_pairsL_2824 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsL_2824 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_pairsL_1056 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.paramsAt
d_paramsAt_2826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_paramsAt_2826 ~v0 ~v1 ~v2 ~v3 ~v4 = du_paramsAt_2826
du_paramsAt_2826 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_paramsAt_2826 v0 v1 v2 v3 v4 v5 v6 = coe du_paramsAt_2304 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.paramsIn
d_paramsIn_2828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_paramsIn_2828 ~v0 ~v1 v2 ~v3 ~v4 = du_paramsIn_2828 v2
du_paramsIn_2828 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_paramsIn_2828 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_paramsIn_2378 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.pickL
d_pickL_2830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_2830 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pickL_2830
du_pickL_2830 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_2830 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_pickL_1770 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.put
d_put_2832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_put_2832 ~v0 ~v1 v2 ~v3 ~v4 = du_put_2832 v2
du_put_2832 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_put_2832 v0 v1 v2 v3 v4 v5 v6 = coe du_put_992 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regM
d_regM_2834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_regM_2834 v0 v1 v2 v3 ~v4 = du_regM_2834 v0 v1 v2 v3
du_regM_2834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_regM_2834 v0 v1 v2 v3
  = coe d_regM_1798 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regO
d_regO_2836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_regO_2836 v0 v1 v2 v3 ~v4 = du_regO_2836 v0 v1 v2 v3
du_regO_2836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_regO_2836 v0 v1 v2 v3
  = coe d_regO_1716 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regOr
d_regOr_2838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_regOr_2838 ~v0 ~v1 v2 ~v3 ~v4 = du_regOr_2838 v2
du_regOr_2838 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_regOr_2838 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_regOr_980 (coe v0) v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regPairs
d_regPairs_2840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_regPairs_2840 ~v0 ~v1 ~v2 ~v3 ~v4 = du_regPairs_2840
du_regPairs_2840 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_regPairs_2840 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_regPairs_1210 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regsToBuf
d_regsToBuf_2842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_regsToBuf_2842 ~v0 ~v1 ~v2 ~v3 ~v4 = du_regsToBuf_2842
du_regsToBuf_2842 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_regsToBuf_2842 v0 v1 v2 v3 v4 v5 v6
  = coe du_regsToBuf_1234 v5 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.regsToNames
d_regsToNames_2844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_regsToNames_2844 v0 v1 v2 v3 ~v4
  = du_regsToNames_2844 v0 v1 v2 v3
du_regsToNames_2844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_regsToNames_2844 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_regsToNames_1260 (coe v0) (coe v1) (coe v2) (coe v3) v5 v7 v9
      v10
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.retOut
d_retOut_2846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_retOut_2846 ~v0 ~v1 v2 ~v3 ~v4 = du_retOut_2846 v2
du_retOut_2846 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_retOut_2846 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_retOut_1562 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.seqC
d_seqC_2848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seqC_2848 v0 v1 v2 v3 ~v4 = du_seqC_2848 v0 v1 v2 v3
du_seqC_2848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_seqC_2848 v0 v1 v2 v3
  = coe d_seqC_1784 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.sl
d_sl_2850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_sl_2850 ~v0 ~v1 v2 ~v3 ~v4 = du_sl_2850 v2
du_sl_2850 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
du_sl_2850 v0 v1 v2 v3 v4 v5 v6 = coe du_sl_958 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.spillFor
d_spillFor_2852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillFor_2852 ~v0 ~v1 ~v2 v3 ~v4 = du_spillFor_2852 v3
du_spillFor_2852 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillFor_2852 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_spillFor_1292 (coe v0) v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.spillRegs
d_spillRegs_2854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillRegs_2854 ~v0 ~v1 ~v2 ~v3 ~v4 = du_spillRegs_2854
du_spillRegs_2854 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillRegs_2854 v0 v1 v2 v3 v4 = coe du_spillRegs_1290
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.srcO
d_srcO_2856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680
d_srcO_2856 ~v0 ~v1 ~v2 ~v3 ~v4 = du_srcO_2856
du_srcO_2856 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680
du_srcO_2856 v0 v1 v2 v3 v4 v5 = coe du_srcO_1342 v5
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.tagM
d_tagM_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tagM_2858 v0 v1 v2 v3 ~v4 = du_tagM_2858 v0 v1 v2 v3
du_tagM_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_tagM_2858 v0 v1 v2 v3
  = coe d_tagM_1792 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.tagR
d_tagR_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tagR_2860 v0 v1 v2 v3 ~v4 = du_tagR_2860 v0 v1 v2 v3
du_tagR_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_tagR_2860 v0 v1 v2 v3
  = coe d_tagR_1794 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.tagS
d_tagS_2862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_tagS_2862 ~v0 ~v1 v2 ~v3 ~v4 = du_tagS_2862 v2
du_tagS_2862 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_tagS_2862 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe du_tagS_1756 (coe v0) v4 v5 v6 v7 v8 v9 v10
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.testC
d_testC_2864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_testC_2864 ~v0 ~v1 v2 ~v3 ~v4 = du_testC_2864 v2
du_testC_2864 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_testC_2864 v0 v1 v2 v3 v4 v5 v6
  = coe du_testC_1572 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.toBuf
d_toBuf_2866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_toBuf_2866 ~v0 ~v1 v2 ~v3 ~v4 = du_toBuf_2866 v2
du_toBuf_2866 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_toBuf_2866 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toBuf_1032 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.toRegsP
d_toRegsP_2868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_toRegsP_2868 ~v0 ~v1 v2 ~v3 ~v4 = du_toRegsP_2868 v2
du_toRegsP_2868 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_toRegsP_2868 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toRegsP_1182 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.toSlot
d_toSlot_2870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_toSlot_2870 ~v0 ~v1 v2 ~v3 ~v4 = du_toSlot_2870 v2
du_toSlot_2870 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_toSlot_2870 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toSlot_1012 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.viaQ
d_viaQ_2872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_viaQ_2872 ~v0 ~v1 ~v2 ~v3 ~v4 = du_viaQ_2872
du_viaQ_2872 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_viaQ_2872 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_viaQ_1246 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.viaS
d_viaS_2874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_viaS_2874 ~v0 ~v1 ~v2 ~v3 ~v4 = du_viaS_2874
du_viaS_2874 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_viaS_2874 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_viaS_1744 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.vopBuf
d_vopBuf_2876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_vopBuf_2876 ~v0 ~v1 v2 ~v3 ~v4 = du_vopBuf_2876 v2
du_vopBuf_2876 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_vopBuf_2876 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_vopBuf_1276 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.InFun.vopReg
d_vopReg_2878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_vopReg_2878 ~v0 ~v1 v2 ~v3 ~v4 = du_vopReg_2878 v2
du_vopReg_2878 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_vopReg_2878 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe du_vopReg_1424 (coe v0) v2 v4 v6 v7 v8 v9
-- Once.LinCore.VCode.Compile.Emit.EmitAt.writesAt
d_writesAt_2896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_writesAt_2896 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writesAt_2896 v2 v3 v4 v5 v6 v7
du_writesAt_2896 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_writesAt_2896 v0 v1 v2 v3 v4 v5
  = let v6 = 0 :: Integer in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
           -> case coe v7 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v9 v10 v11
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v3 v4 v5)
                       (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_930 (coe v1))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v9 v10 v11
                  -> coe v2 v9
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v9 v10 v11 v12
                  -> coe v0
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v9 v10 v11
                  -> coe v2 v9
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.Emit.EmitAt.allocOf
d_allocOf_2954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocOf_2954 v0 ~v1 v2 v3 v4 v5 = du_allocOf_2954 v0 v2 v3 v4 v5
du_allocOf_2954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocOf_2954 v0 v1 v2 v3 v4
  = coe
      du_allocU_2962 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_usesF_890 (coe v4)) (coe v4)
-- Once.LinCore.VCode.Compile.Emit.EmitAt._.allocU
d_allocU_2962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocU_2962 v0 ~v1 v2 v3 v4 ~v5 v6 v7
  = du_allocU_2962 v0 v2 v3 v4 v6 v7
du_allocU_2962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocU_2962 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_allocV_276 (coe v0)
      (coe v1)
      (coe
         du_writesAt_2896 (coe v1) (coe v2) (coe v3)
         (coe (\ v6 v7 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         (\ v6 ->
            coe
              du_writesAt_2896 (coe v1) (coe v2) (coe v3)
              (coe du_quiet_2492 (coe v2) (coe v4) (coe v6))))
      (coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitAt.colOf
d_colOf_2974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
d_colOf_2974 v0 ~v1 v2 v3 v4 v5 = du_colOf_2974 v0 v2 v3 v4 v5
du_colOf_2974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
du_colOf_2974 v0 v1 v2 v3 v4
  = coe
      du_colA_2392
      (coe du_allocOf_2954 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.pickLoop
d_pickLoop_2978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoop_2978 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_pickLoop_2978 v5 v6
du_pickLoop_2978 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_pickLoop_2978 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      (:) v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitAt.allocF
d_allocF_2988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_2988 v0 ~v1 v2 v3 v4 v5 = du_allocF_2988 v0 v2 v3 v4 v5
du_allocF_2988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocF_2988 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_allocV_276 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v1 (1 :: Integer))
      (coe
         du_writesAt_2896 (coe v1) (coe v2) (coe v3)
         (coe (\ v5 v6 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         (\ v5 ->
            coe
              du_writesAt_2896 (coe v1) (coe v2) (coe v3)
              (coe du_quiet_2492 (coe v2) (coe du_usesF_890 (coe v4)) (coe v5))))
      (coe v4)
-- Once.LinCore.VCode.Compile.Emit.EmitAt.skipF
d_skipF_2998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Integer
d_skipF_2998 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_skipF_2998 v2 v5
du_skipF_2998 :: Integer -> Integer -> Integer
du_skipF_2998 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
      (coe v1) (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.colF
d_colF_3002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
d_colF_3002 v0 ~v1 v2 v3 v4 v5 v6 = du_colF_3002 v0 v2 v3 v4 v5 v6
du_colF_3002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
du_colF_3002 v0 v1 v2 v3 v4 v5
  = coe
      du_skipF_2998 (coe v1)
      (coe
         du_colA_2392
         (coe du_allocF_2988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe v5))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.countF
d_countF_3008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_countF_3008 v0 ~v1 v2 v3 v4 v5 = du_countF_3008 v0 v2 v3 v4 v5
du_countF_3008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_countF_3008 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_allocF_2988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v1 (1 :: Integer)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_allocF_2988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_allocF_2988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.rF
d_rF_3012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_rF_3012 ~v0 ~v1 v2 ~v3 ~v4 = du_rF_3012 v2
du_rF_3012 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_rF_3012 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60
      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.bareAt
d_bareAt_3014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bareAt_3014 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_inRegsN_908 (coe v2) (coe du_retsF_938 (coe v5)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_argsInRegs_912 (coe v2)
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v5))))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18 (coe du_frameless_2518)
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_regsToNames_1260 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe (0 :: Integer))
                  (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1112)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v5)))
               (coe
                  d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v5))
                  (coe (0 :: Integer)) (coe (0 :: Integer))
                  (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5))
                  (coe du_usesF_890 (coe v5)) (coe v5)))))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed
d_regFramed_3018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_regFramed_3018 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_pushesF_2550 (coe v5))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            d_bareAt_3014 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5)))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.keepF
d_keepF_3022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_keepF_3022 ~v0 ~v1 v2 ~v3 ~v4 v5 v6 = du_keepF_3022 v2 v5 v6
du_keepF_3022 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_keepF_3022 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0) (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3628
               (coe du_rF_3012 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630
                     (coe du_rF_3012 (coe v0))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.viaF
d_viaF_3028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_viaF_3028 ~v0 ~v1 v2 v3 v4 v5 = du_viaF_3028 v2 v3 v4 v5
du_viaF_3028 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
du_viaF_3028 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684 v7
                  -> case coe v7 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 v8
                         -> coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                                       (coe du_rF_3012 (coe v0)) (coe v8)))
                                 (coe v6))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       _ -> coe v4
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686 v7
                  -> case coe v7 of
                       0 -> coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682
                                    (coe du_rF_3012 (coe v0)))
                                 (coe v6))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       _ -> coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3688
                                    (coe du_rF_3012 (coe v0)) (coe v7))
                                 (coe v6))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v5 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3674 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 (coe v5)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                             (coe du_rF_3012 (coe v0)) (coe v7)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3706
           -> coe du_keepF_3022 (coe v0) (coe v0) (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3712 v5 v6 v7
           -> coe
                du_keepF_3022 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_930 (coe v1))
                (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3622 v6
                  -> coe du_keepF_3022 (coe v0) (coe v2 v6) (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636 v6
                  -> coe du_keepF_3022 (coe v0) (coe v2 v6) (coe v3)
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Emit.EmitAt.pickLoops
d_pickLoops_3060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoops_3060 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6
  = du_pickLoops_3060 v5 v6
du_pickLoops_3060 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_pickLoops_3060 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v0
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe du_pickLoop_2978 (coe v2) (coe v4))
                    (coe du_pickLoops_3060 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.alignOf
d_alignOf_3080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_alignOf_3080 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_alignOf_3080 v3 v5 v6
du_alignOf_3080 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_alignOf_3080 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2)))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_align'45'1_928 (coe v0))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare
d_bare_3084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bare_3084 v0 v1 v2 v3 v4 ~v5 v6 = du_bare_3084 v0 v1 v2 v3 v4 v6
du_bare_3084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_bare_3084 v0 v1 v2 v3 v4 v5
  = coe
      d_bareAt_3014 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf
d_frOf_3088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frOf_3088 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_bare_3084 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.FrameSize.d_round_32
         (coe du_alignOf_3080 (coe v3) (coe v5) (coe v6))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v6))
         (coe
            addInt
            (coe addInt (coe (1 :: Integer)) (coe du_bufOf_2388 (coe v6)))
            (coe
               MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
               (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe du_allocOf_2954 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6)))
                  (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (1 :: Integer) v2))
               v2)))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.funC
d_funC_3092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_funC_3092 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe
               d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_saveIf_2554
            (coe du_inRegsN_908 (coe v2) (coe du_retsF_938 (coe v6)))
            (coe du_bufOf_2388 (coe v6)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
               (coe
                  du_argsInRegs_912 (coe v2)
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
               (coe
                  du_regsToNames_1260 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe du_bufOf_2388 (coe v6))
                  (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1112)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6)))
               (coe
                  du_paramsIn_2378 (coe v2) (coe du_bufOf_2388 (coe v6))
                  (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe (0 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
            (coe
               d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
               (coe du_bufOf_2388 (coe v6))
               (coe
                  d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6))
               (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
               (coe du_usesF_890 (coe v6)) (coe v6))))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.funsC
d_funsC_3096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_funsC_3096 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_funC_3092 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v7))
             (coe
                d_funsC_3096 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC
d_progC_3102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_progC_3102 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3624
            (coe
               d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_3658)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe du_bufOf_2388 (coe v6))
            (coe
               d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
            (coe du_usesF_890 (coe v6)) (coe v6))
         (coe
            d_funsC_3096 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v7)))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frF
d_frF_3108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frF_3108 v0 ~v1 v2 v3 v4 v5 v6 = du_frF_3108 v0 v2 v3 v4 v5 v6
du_frF_3108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_frF_3108 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.FrameSize.d_round_32
      (coe du_alignOf_3080 (coe v2) (coe v4) (coe v5))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v5))
      (coe
         addInt
         (coe addInt (coe (1 :: Integer)) (coe du_bufOf_2388 (coe v5)))
         (coe
            MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
            (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
               (coe du_countF_3008 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
               (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (1 :: Integer) v1))
            v1))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.framedC
d_framedC_3112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_framedC_3112 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe
               du_frF_3108 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_saveIf_2554
            (coe du_inRegsN_908 (coe v2) (coe du_retsF_938 (coe v6)))
            (coe du_bufOf_2388 (coe v6)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
               (coe
                  du_argsInRegs_912 (coe v2)
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
               (coe
                  du_regsToNames_1260 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe du_bufOf_2388 (coe v6))
                  (coe du_colF_3002 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1112)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6)))
               (coe
                  du_paramsIn_2378 (coe v2) (coe du_bufOf_2388 (coe v6))
                  (coe du_colF_3002 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe (0 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686
                     (coe (0 :: Integer)))
                  (coe du_rF_3012 (coe v2)))
               (coe
                  MAlonzo.Code.Data.List.Base.du_concatMap_246
                  (coe du_viaF_3028 (coe v2) (coe v3) (coe v4))
                  (coe
                     d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
                     (coe du_bufOf_2388 (coe v6))
                     (coe
                        du_frF_3108 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
                     (coe du_colF_3002 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                     (coe du_usesF_890 (coe v6)) (coe v6))))))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.funR
d_funR_3116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_funR_3116 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_regFramed_3018 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v6))
      (coe
         d_framedC_3112 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6))
      (coe
         d_funC_3092 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.funsR
d_funsR_3120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_funsR_3120 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_funR_3116 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v7))
             (coe
                d_funsR_3120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progR
d_progR_3126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700]
d_progR_3126 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3624
            (coe
               d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_3658)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            d_bodyC_2352 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe du_bufOf_2388 (coe v6))
            (coe
               d_frOf_3088 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe du_colOf_2974 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
            (coe du_usesF_890 (coe v6)) (coe v6))
         (coe
            d_funsR_3120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v7)))
