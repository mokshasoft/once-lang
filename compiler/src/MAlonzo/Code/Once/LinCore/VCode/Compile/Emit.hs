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
d_labOf_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_labOf_354 ~v0 v1 v2 = du_labOf_354 v1 v2
du_labOf_354 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_labOf_354 v0 v1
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.inlOp
d_inlOp_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inlOp_380 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_inlOp_380 v3 v5 v6 v7
du_inlOp_380 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inlOp_380 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_910 v0 v1 v2 v3
-- Once.LinCore.VCode.Compile.Emit.EmitH.Kind
d_Kind_384 a0 a1 a2 a3 a4 = ()
data T_Kind_384 = C_k'45'reg_386 | C_k'45'mem_388 | C_k'45'none_390
-- Once.LinCore.VCode.Compile.Emit.EmitH.kind
d_kind_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
d_kind_394 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_394 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.wordsB
d_wordsB_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsB_398 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_wordsB_398 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pureE
d_pureE_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_406 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_pureE_406 v6
du_pureE_406 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_406 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.regK
d_regK_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Kind_384 -> Bool
d_regK_408 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_regK_408 v5
du_regK_408 :: T_Kind_384 -> Bool
du_regK_408 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         C_k'45'reg_386 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.regSig
d_regSig_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_regSig_410 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_regSig_410 v3 v5
du_regSig_410 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.regSigL
d_regSigL_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
d_regSigL_414 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_regSigL_414 v3 v5 v6
du_regSigL_414 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_inlineL_916 v0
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.Loc
d_Loc_420 a0 a1 a2 a3 a4 = ()
data T_Loc_420 = C_lr_422 Integer | C_ls_424 Integer | C_lo_426
-- Once.LinCore.VCode.Compile.Emit.EmitH.eqLoc
d_eqLoc_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> T_Loc_420 -> Bool
d_eqLoc_428 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_eqLoc_428 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.tmpL
d_tmpL_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
d_tmpL_454 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_tmpL_454 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pairStep
d_pairStep_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairStep_466 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pairStep_466 v5 v6 v7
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.moveL
d_moveL_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_moveL_474 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_moveL_474 v5
du_moveL_474 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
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
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_lo_426
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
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
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    C_lo_426
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_lo_426
               -> case coe v2 of
                    C_lr_422 v3
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_424 v3
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v3)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.readBy
d_readBy_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readBy_500 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_readBy_500 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pick
d_pick_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick_510 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_pick_510 v5 v6 v7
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.redirect
d_redirect_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_redirect_524 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_redirect_524 v5 v6 v7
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pmGo
d_pmGo_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmGo_534 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v8 = subInt (coe v6) (coe (1 :: Integer)) in
           coe
             (coe
                d_pmStep_536 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8) (coe v7)
                (coe
                   du_pick_510 (coe v7)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v7)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.pmStep
d_pmStep_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmStep_536 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v10)
                    (coe
                       d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v7 of
             [] -> coe v7
             (:) v9 v10
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12) (coe v5))
                           (coe
                              d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v6)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_map_22
                                    (coe du_redirect_524 (coe v5) (coe v12)) (coe v10))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.pmSeq
d_pmSeq_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmSeq_572 v0 v1 v2 v3 v4 v5
  = coe
      d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_tmpL_454 (coe v5))
      (coe
         addInt
         (coe
            addInt (coe (1 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
      (coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitH.movesL
d_movesL_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesL_576 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_movesL_576 v5
du_movesL_576 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_movesL_576 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_moveL_474 (coe v1)) (coe du_movesL_576 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.stepB
d_stepB_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
d_stepB_582 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_stepB_582 v5 v6 v7
du_stepB_582 :: T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
du_stepB_582 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqLoc_428 (coe v2) (coe v1)) (coe v0) (coe v2)
-- Once.LinCore.VCode.Compile.Emit.EmitH.backL
d_backL_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
d_backL_590 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_backL_590 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.tgtOf
d_tgtOf_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_tgtOf_602 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_tgtOf_602 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.allM
d_allM_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allM_612 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_allM_612 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.srcOf
d_srcOf_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_srcOf_622 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_srcOf_622 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.rdOK
d_rdOK_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_rdOK_632 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_rdOK_632 v5 v6 v7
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.inMs
d_inMs_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
d_inMs_650 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_inMs_650 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.isLo
d_isLo_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Loc_420 -> Bool
d_isLo_656 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_isLo_656 v5
du_isLo_656 :: T_Loc_420 -> Bool
du_isLo_656 v0
  = case coe v0 of
      C_lr_422 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_ls_424 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_lo_426 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.loOK
d_loOK_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_loOK_658 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_loOK_658 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pmOK
d_pmOK_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_pmOK_664 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_pmOK_664 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.maxN
d_maxN_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] -> Integer
d_maxN_678 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_maxN_678 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.namesI
d_namesI_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_namesI_684 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_namesI_684 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.bufI
d_bufI_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_796 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_bufI_796 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.sizeC
d_sizeC_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_826 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_sizeC_826 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.sizeBs
d_sizeBs_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_850 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_sizeBs_850 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.sizeF
d_sizeF_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_862 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_sizeF_862 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.usesC
d_usesC_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesC_868 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_usesC_868 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.usesF
d_usesF_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_usesF_890 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_usesF_890 v5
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.countN
d_countN_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> [Integer] -> Integer
d_countN_898 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_countN_898 v5 v6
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.inRegsN
d_inRegsN_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Bool
d_inRegsN_908 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_inRegsN_908 v2 v5
du_inRegsN_908 :: Integer -> Integer -> Bool
du_inRegsN_908 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitH.retsC
d_retsC_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_912 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_retsC_912 v5
du_retsC_912 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_912 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_retsC_912 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Data.List.Base.du_length_268 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.retsF
d_retsF_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_934 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_retsF_934 v5
du_retsF_934 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_934 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 ->
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
              (coe
                 du_retsC_912
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
      (coe
         du_retsC_912
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.sl
d_sl_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_sl_954 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_sl_954 v2 v6 v8 v10
du_sl_954 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_sl_954 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Slot.d_slot_24 (coe v0)
      (coe v1) (coe v2 v3)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.inReg
d_inReg_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_inReg_958 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10
  = du_inReg_958 v2 v8 v10
du_inReg_958 :: Integer -> (Integer -> Integer) -> Integer -> Bool
du_inReg_958 v0 v1 v2 = coe ltInt (coe v1 v2) (coe v0)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.gp
d_gp_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_962 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10
  = du_gp_962 v8 v10
du_gp_962 ::
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_962 v0 v1
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0 v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.locN
d_locN_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_locN_966 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_locN_966 v2 v6 v8 v10
du_locN_966 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_locN_966 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3)) (coe v2 v3)
      (coe
         addInt (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe v0))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.get
d_get_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_get_970 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_get_970 v2 v6 v8 v10 v11
du_get_970 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_get_970 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v4))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
            (coe du_gp_962 (coe v2) (coe v4)))
         (coe v3))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
               (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v4))))
         (coe v3))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.put
d_put_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_put_976 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_put_976 v2 v6 v8 v10
du_put_976 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_put_976 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe du_gp_962 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
               (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.into
d_into_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_into_980 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_into_980 v2 v6 v8 v10 v11
du_into_980 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_into_980 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 (coe v4)
            (coe du_gp_962 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 (coe v4)
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                  (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.litInto
d_litInto_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_litInto_986 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_litInto_986 v2 v6 v8 v10 v11
du_litInto_986 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_litInto_986 v0 v1 v2 v3 v4
  = let v5
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
              (coe du_put_976 (coe v0) (coe v1) (coe v2) (coe v3)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 v6 v7
           -> case coe v7 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
                  -> coe du_into_980 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.toSlot
d_toSlot_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_toSlot_996 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_toSlot_996 v2 v6 v8 v10 v11
du_toSlot_996 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_toSlot_996 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
            (coe du_gp_962 (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v4)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                  (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v4)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.fromSlot
d_fromSlot_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_fromSlot_1002 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_fromSlot_1002 v2 v6 v8 v10 v11
du_fromSlot_1002 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_fromSlot_1002 v0 v1 v2 v3 v4
  = coe
      du_into_980 (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.base
d_base_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_1008 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_base_1008 v2 v6 v8 v10
du_base_1008 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_1008 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe du_gp_962 (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                     (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.lab
d_lab_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_1012 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_lab_1012 v5 v10
du_lab_1012 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_1012 v0 v1 = coe du_labOf_354 (coe v0) (coe v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.toBuf
d_toBuf_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_toBuf_1016 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_toBuf_1016 v2 v6 v8 v10 v11
du_toBuf_1016 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_toBuf_1016 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toSlot_996 (coe v0) (coe v1) (coe v2) (coe v5) (coe v3))
             (coe
                du_toBuf_1016 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.fromBuf
d_fromBuf_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_fromBuf_1026 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_fromBuf_1026 v2 v6 v8 v10 v11
du_fromBuf_1026 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_fromBuf_1026 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_fromSlot_1002 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe
                du_fromBuf_1026 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.locOf
d_locOf_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
d_locOf_1036 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_locOf_1036 v2 v6 v8 v10
du_locOf_1036 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> T_Loc_420
du_locOf_1036 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe C_lr_422 (coe v2 v3))
      (coe C_ls_424 (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.pairsL
d_pairsL_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsL_1040 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_pairsL_1040 v2 v6 v8 v10 v11
du_pairsL_1040 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsL_1040 v0 v1 v2 v3 v4
  = case coe v3 of
      [] -> coe v3
      (:) v5 v6
        -> case coe v4 of
             [] -> coe v4
             (:) v7 v8
               -> coe
                    du_pairStep_466
                    (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v5))
                    (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe du_pairsL_1040 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.pairsA
d_pairsA_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsA_1056 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_pairsA_1056 v2 v6 v8 v10 v11
du_pairsA_1056 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsA_1056 v0 v1 v2 v3 v4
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
                       (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_pairsA_1056 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.differ
d_differ_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_1072 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_differ_1072 v2 v6 v8 v10 v11
du_differ_1072 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_1072 v0 v1 v2 v3 v4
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
                       eqInt (coe du_locN_966 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locN_966 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_differ_1072 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_differ_1072 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                du_differ_1072 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.bufMoves
d_bufMoves_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bufMoves_1090 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_bufMoves_1090 v2 v6 v8 v10 v11
du_bufMoves_1090 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bufMoves_1090 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1016 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_differ_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
      (coe
         du_fromBuf_1026 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_differ_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.movesChk
d_movesChk_1096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesChk_1096 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12
  = du_movesChk_1096 v2 v6 v8 v10 v11 v12
du_movesChk_1096 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_movesChk_1096 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_pmOK_664
         (coe du_pairsA_1056 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe v5))
      (coe du_movesL_576 (coe v5))
      (coe du_bufMoves_1090 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.movesTo
d_movesTo_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesTo_1104 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12
  = du_movesTo_1104 v0 v1 v2 v3 v4 v6 v8 v10 v11 v12
du_movesTo_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_movesTo_1104 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_movesChk_1096 (coe v2) (coe v5) (coe v6) (coe v9) (coe v7 v8)
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            du_pairsL_1040 (coe v2) (coe v5) (coe v6) (coe v9) (coe v7 v8)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.goto
d_goto_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_goto_1112 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_goto_1112 v5 v10 v11
du_goto_1112 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_goto_1112 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v2) (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3610
               (coe du_lab_1012 (coe v0) (coe v2))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.jumpTo
d_jumpTo_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_jumpTo_1118 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 ~v9 v10 v11 v12 v13
  = du_jumpTo_1118 v0 v1 v2 v3 v4 v5 v6 v8 v10 v11 v12 v13
du_jumpTo_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_jumpTo_1118 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v6) (coe v7) (coe v8) (coe v10) (coe v11))
      (coe du_goto_1112 (coe v5) (coe v9) (coe v10))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.argC
d_argC_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_argC_1128 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_argC_1128 v2 v6 v8 v10 v11
du_argC_1128 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_argC_1128 v0 v1 v2 v3 v4
  = case coe v3 of
      C_k'45'reg_386
        -> case coe v4 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
                          (coe (0 :: Integer)))
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                       (coe v4))
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       du_get_970 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_388
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_k'45'none_390
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.ansC
d_ansC_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_ansC_1136 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_ansC_1136 v10 v11
du_ansC_1136 ::
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_ansC_1136 v0 v1
  = case coe v0 of
      C_k'45'reg_386 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_388
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_390 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.outC
d_outC_1144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_outC_1144 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12
  = du_outC_1144 v2 v6 v8 v10 v11 v12
du_outC_1144 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_outC_1144 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_k'45'reg_386
        -> case coe v5 of
             [] -> coe v5
             (:) v6 v7 -> coe du_put_976 (coe v0) (coe v1) (coe v2) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_388
        -> coe du_fromBuf_1026 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      C_k'45'none_390 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.areaIf
d_areaIf_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_areaIf_1160 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_areaIf_1160 v10
du_areaIf_1160 ::
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_areaIf_1160 v0
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.callArea
d_callArea_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callArea_1162 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_callArea_1162 v2 v6 v8 v10
du_callArea_1162 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_callArea_1162 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1016 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684
               (coe (0 :: Integer)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.toRegsP
d_toRegsP_1166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_toRegsP_1166 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_toRegsP_1166 v2 v6 v8 v10 v11
du_toRegsP_1166 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_toRegsP_1166 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe C_lr_422 (coe v3)))
             (coe
                du_toRegsP_1166 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.fromRegsP
d_fromRegsP_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_fromRegsP_1176 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_fromRegsP_1176 v2 v6 v8 v10 v11
du_fromRegsP_1176 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_fromRegsP_1176 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_lr_422 (coe v3))
                (coe du_locOf_1036 (coe v0) (coe v1) (coe v2) (coe v5)))
             (coe
                du_fromRegsP_1176 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.dropSame
d_dropSame_1186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_dropSame_1186 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_dropSame_1186 v10
du_dropSame_1186 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_dropSame_1186 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    du_pairStep_466 (coe v3) (coe v4) (coe du_dropSame_1186 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.regPairs
d_regPairs_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_regPairs_1194 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_regPairs_1194 v10 v11
du_regPairs_1194 ::
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_regPairs_1194 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_lr_422 (coe v0))
                   (coe C_ls_424 (coe v0)))
                (coe
                   du_regPairs_1194 (coe addInt (coe (1 :: Integer)) (coe v0))
                   (coe v2)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.bufPairs
d_bufPairs_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bufPairs_1202 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_bufPairs_1202 v10 v11
du_bufPairs_1202 ::
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bufPairs_1202 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_ls_424 (coe v0))
                   (coe C_lr_422 (coe v0)))
                (coe
                   du_bufPairs_1202 (coe addInt (coe (1 :: Integer)) (coe v0))
                   (coe v2)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.regsToBuf
d_regsToBuf_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_regsToBuf_1210 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_regsToBuf_1210 v10 v11
du_regsToBuf_1210 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_regsToBuf_1210 v0 v1
  = coe du_movesL_576 (coe du_regPairs_1194 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.bufToRegs
d_bufToRegs_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bufToRegs_1216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_bufToRegs_1216 v10 v11
du_bufToRegs_1216 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bufToRegs_1216 v0 v1
  = coe du_movesL_576 (coe du_bufPairs_1202 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.viaQ
d_viaQ_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_viaQ_1222 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_viaQ_1222 v10 v11 v12
du_viaQ_1222 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_viaQ_1222 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_pmOK_664 (coe v0) (coe v1)) (coe du_movesL_576 (coe v1))
      (coe v2)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.namesToRegs
d_namesToRegs_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_namesToRegs_1230 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_namesToRegs_1230 v0 v1 v2 v3 v4 v6 v8 v10
du_namesToRegs_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_namesToRegs_1230 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_viaQ_1222
      (coe
         du_toRegsP_1166 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
         (coe v7))
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            du_dropSame_1186
            (coe
               du_toRegsP_1166 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
               (coe v7))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_toBuf_1016 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
            (coe v7))
         (coe
            du_bufToRegs_1216 (coe (0 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v7)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.regsToNames
d_regsToNames_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_regsToNames_1234 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_regsToNames_1234 v0 v1 v2 v3 v4 v6 v8 v10
du_regsToNames_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_regsToNames_1234 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_viaQ_1222
      (coe
         du_fromRegsP_1176 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
         (coe v7))
      (coe
         d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe
            du_dropSame_1186
            (coe
               du_fromRegsP_1176 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
               (coe v7))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_regsToBuf_1210 (coe (0 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v7))
         (coe
            du_fromBuf_1026 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
            (coe v7)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.callPass
d_callPass_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callPass_1238 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_callPass_1238 v0 v1 v2 v3 v4 v6 v8 v10 v11
du_callPass_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_callPass_1238 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_inRegsN_908 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v7))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_namesToRegs_1230 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6) (coe v7))
         (coe
            du_areaIf_1160
            (coe
               du_inRegsN_908 (coe v2)
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v8))))
      (coe du_callArea_1162 (coe v2) (coe v5) (coe v6) (coe v7))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.callBack
d_callBack_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callBack_1244 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_callBack_1244 v0 v1 v2 v3 v4 v6 v8 v10
du_callBack_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_callBack_1244 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_inRegsN_908 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v7))
      (coe
         du_regsToNames_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6) (coe v7))
      (coe
         du_fromBuf_1026 (coe v2) (coe v5) (coe v6) (coe (0 :: Integer))
         (coe v7))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.vopBuf
d_vopBuf_1248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_vopBuf_1248 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12
  = du_vopBuf_1248 v2 v6 v8 v10 v11 v12
du_vopBuf_1248 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_vopBuf_1248 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_1016 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_argC_1128 (coe v0) (coe v1) (coe v2)
            (coe
               du_kind_394
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
            (coe v4))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_ansC_1136
               (coe
                  du_kind_394
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3710
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3)))
               (coe
                  du_outC_1144 (coe v0) (coe v1) (coe v2)
                  (coe
                     du_kind_394
                     (coe
                        MAlonzo.Code.Once.SigOp.Info.d_conB_122
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))))
                  (coe MAlonzo.Code.Data.List.Base.du_length_268 v4) (coe v5)))))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.spillRegs
d_spillRegs_1262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillRegs_1262 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_spillRegs_1262
du_spillRegs_1262 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillRegs_1262
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.spillFor
d_spillFor_1264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillFor_1264 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_spillFor_1264 v3 v10 v11
du_spillFor_1264 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillFor_1264 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_934 v0
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)) v2)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_spillRegs_1262)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.consR
d_consR_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_1270 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_consR_1270 v10 v11 v12
du_consR_1270 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_1270 v0 v1 v2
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.Mem′
d_Mem'8242'_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> [Integer] -> ()
d_Mem'8242'_1284 = erased
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.litO
d_litO_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
d_litO_1286 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_litO_1286 v10
du_litO_1286 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
du_litO_1286 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.litsM
d_litsM_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
d_litsM_1292 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_litsM_1292 v10 v11 v12
du_litsM_1292 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
du_litsM_1292 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v2 of
             0 -> coe du_litO_1286 (coe v0 v3)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_litsM_1292 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.okO
d_okO_1312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
d_okO_1312 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_okO_1312 v3 v10
du_okO_1312 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
du_okO_1312 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v2 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_918 (coe v0)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_920 (coe v0)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.srcO
d_srcO_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678
d_srcO_1314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_srcO_1314 v10
du_srcO_1314 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678
du_srcO_1314 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674 (coe v1)
                (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3694
             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.opRegs
d_opRegs_1324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_opRegs_1324 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12) (coe v12))
      (:) v13 v14
        -> coe
             d_opAt_1326 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v10 v13)
             (coe v13) (coe v11) (coe v14)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.opAt
d_opAt_1326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_opAt_1326 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
        -> coe
             d_opKn_1328 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe du_okO_1312 (coe v3) (coe v15)) (coe v15) (coe v13) (coe v14)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v12))
             (coe
                du_consR_1270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786
                   (coe du_gp_962 (coe v8) (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v13) (coe v14)))
             (coe
                d_opLd_1330 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                      (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v12))))
                (coe v13) (coe v14))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.opKn
d_opKn_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_opKn_1328 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = if coe v11
      then coe
             du_consR_1270 (coe v12)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v13) (coe v14))
      else coe
             d_opLd_1330 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe du_srcO_1314 (coe v12)) (coe v13) (coe v14)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.opLd
d_opLd_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opLd_1330 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v12 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v14 v15
        -> coe
             du_consR_1270
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 (coe v14))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 (coe v11)
                   (coe v14))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v15) (coe v13))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.noMem
d_noMem_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_noMem_1394 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_noMem_1394
du_noMem_1394 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_noMem_1394 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.vopReg
d_vopReg_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_vopReg_1396 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12 v13
  = du_vopReg_1396 v2 v6 v8 v10 v11 v12 v13
du_vopReg_1396 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_vopReg_1396 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              du_vopBuf_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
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
                                        (coe du_inReg_958 (coe v0) (coe v2) (coe v8))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716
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
                                                 (coe v12) (coe du_gp_962 (coe v2) (coe v8))))
                                           (coe v9))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716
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
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                                                    (coe
                                                       du_sl_954 (coe v0) (coe v1) (coe v2)
                                                       (coe v8))))
                                              (coe v9))))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.insC
d_insC_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_insC_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_locN_966 (coe v2) (coe v6) (coe v8) (coe v12))
                (coe du_locN_966 (coe v2) (coe v6) (coe v8) (coe v11)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_958 (coe v2) (coe v8) (coe v12))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                            (coe du_gp_962 (coe v8) (coe v12)))
                         (coe du_gp_962 (coe v8) (coe v11)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                         (coe du_gp_962 (coe v8) (coe v12))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                            (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   du_into_980 (coe v2) (coe v6) (coe v8) (coe v11)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v12))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v12)))
             (coe
                du_into_980 (coe v2) (coe v6) (coe v8) (coe v11)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v12)))
                      (coe v13))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v11)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_958 (coe v2) (coe v8) (coe v13))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe du_gp_962 (coe v8) (coe v13))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v11)))
                         (coe v12)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                            (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v13))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v11)))
                            (coe v12)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v12)))
             (coe
                du_into_980 (coe v2) (coe v6) (coe v8) (coe v11)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3686
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v12)))
                   (coe v13)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_alloc'45'any_922 (coe v3))
                (coe du_inReg_958 (coe v2) (coe v8) (coe v11)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3714
                   (coe du_gp_962 (coe v8) (coe v11)) (coe v12))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3714
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12))
                (coe du_put_976 (coe v2) (coe v6) (coe v8) (coe v11)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_970 (coe v2) (coe v6) (coe v8)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3720
                   (coe v12))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v11 v12 v13
        -> coe
             du_litInto_986 (coe v2) (coe v6) (coe v8) (coe v12)
             (coe v1 v11 v13)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v11 v12
        -> coe
             du_into_980 (coe v2) (coe v6) (coe v8) (coe v11)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3688 (coe v12))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v11 v12
        -> coe
             du_into_980 (coe v2) (coe v6) (coe v8) (coe v11)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3696 (coe v12))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_regSig_410 (coe v3) (coe v11))
             (coe
                du_vopReg_1396 (coe v2) (coe v6) (coe v8) (coe v11) (coe v12)
                (coe v13)
                (coe
                   d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (\ v14 -> coe du_noMem_1394)
                   (coe
                      du_spillFor_1264 (coe v3) (coe v11)
                      (coe du_litsM_1292 (\ v14 -> coe du_noMem_1394) (coe v12)))
                   (coe v12)))
             (coe
                du_vopBuf_1248 (coe v2) (coe v6) (coe v8) (coe v11) (coe v12)
                (coe v13))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_970 (coe v2) (coe v6) (coe v8)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_846))
                (coe du_put_976 (coe v2) (coe v6) (coe v8) (coe v11)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_970 (coe v2) (coe v6) (coe v8)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_848))
                (coe du_put_976 (coe v2) (coe v6) (coe v8) (coe v11)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_callPass_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v6) (coe v8) (coe v12) (coe v13))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3620
                      (coe v11)))
                (coe
                   du_callBack_1244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6) (coe v8) (coe v13)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v11 v12 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_970 (coe v2) (coe v6) (coe v8)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3686
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v12 (1 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3712)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_callPass_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                            (coe v6) (coe v8) (coe v13) (coe v14))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3704)
                            (coe
                               du_callBack_1244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                               (coe v6) (coe v8) (coe v14)))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v11 v12 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_970 (coe v2) (coe v6) (coe v8)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   du_get_970 (coe v2) (coe v6) (coe v8)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v12))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3724
                      (coe v13))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3626
                      (coe du_gp_962 (coe v8) (coe v11))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3626
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3628
                      (coe du_gp_962 (coe v8) (coe v11))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3628
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v11)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3630
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_1008 (coe v2) (coe v6) (coe v8) (coe v11)))
                      (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862
                      (coe du_gp_962 (coe v8) (coe v11)) (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_864
                      (coe du_gp_962 (coe v8) (coe v11)) (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_864
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866
                      (coe du_gp_962 (coe v8) (coe v11)) (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868
                      (coe du_gp_962 (coe v8) (coe v11)) (coe v12)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v12)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_870))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 (coe v11)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_958 (coe v2) (coe v8) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3632
                      (coe du_gp_962 (coe v8) (coe v11))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                         (coe du_sl_954 (coe v2) (coe v6) (coe v8) (coe v11))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3632
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v11 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_callPass_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v6) (coe v8) (coe v12) (coe v13))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3634
                      (coe v11)))
                (coe
                   du_callBack_1244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6) (coe v8) (coe v13)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.retOut
d_retOut_1534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_retOut_1534 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_retOut_1534 v2 v6 v8 v10 v11
du_retOut_1534 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_retOut_1534 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_958 (coe v0) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                      (coe du_gp_962 (coe v2) (coe v5))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                            (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v5))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                du_retOut_1534 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.testC
d_testC_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_testC_1544 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_testC_1544 v2 v6 v8 v10
du_testC_1544 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_testC_1544 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_958 (coe v0) (coe v2) (coe v3))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672
                  (coe du_sl_954 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.br
d_br_1548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_br_1548 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
  = du_br_1548 v2 v8 v10 v11 v12
du_br_1548 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_br_1548 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_836
            (coe
               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
               (coe du_inReg_958 (coe v0) (coe v1) (coe v2))
               (coe du_gp_962 (coe v1) (coe v2))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
         (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.brtK
d_brtK_1556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtK_1556 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12 v13
            v14 v15 v16 v17
  = du_brtK_1556 v5 v10 v11 v12 v13 v14 v15 v16 v17
du_brtK_1556 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtK_1556 v0 v1 v2 v3 v4 v5 v6 v7 v8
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
                                (coe du_lab_1012 (coe v0) (coe v6)))
                             (coe v8))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                v4 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                (coe du_lab_1012 (coe v0) (coe v5)))
                             (coe du_goto_1112 (coe v0) (coe v1) (coe v6)))))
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
                             (coe du_lab_1012 (coe v0) (coe v5)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                (coe du_goto_1112 (coe v0) (coe v1) (coe v6))))))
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
                             (coe du_lab_1012 (coe v0) (coe v6)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                (coe du_goto_1112 (coe v0) (coe v1) (coe v5))))))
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
                             (coe du_lab_1012 (coe v0) (coe v2)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3610
                                         (coe du_lab_1012 (coe v0) (coe v6))))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                                         (coe
                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3608
                                            (coe du_lab_1012 (coe v0) (coe v2))))
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                            (coe du_goto_1112 (coe v0) (coe v1) (coe v5))))))))))
                    (coe addInt (coe (1 :: Integer)) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.brtC
d_brtC_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtC_1622 ~v0 ~v1 v2 ~v3 ~v4 v5 v6 ~v7 v8 ~v9 v10 v11 v12
  = du_brtC_1622 v2 v5 v6 v8 v10 v11 v12
du_brtC_1622 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtC_1622 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_brtK_1556 (coe v1) (coe v4) (coe v5)
      (coe du_testC_1544 (coe v0) (coe v2) (coe v3) (coe v6))
      (coe du_br_1548 (coe v0) (coe v3) (coe v6))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.cmpOfE
d_cmpOfE_1634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_cmpOfE_1634 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_cmpOfE_1634 v12
du_cmpOfE_1634 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_cmpOfE_1634 v0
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.brc
d_brc_1638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_brc_1638 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12 v13
           v14
  = du_brc_1638 v10 v11 v12 v13 v14
du_brc_1638 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_brc_1638 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838 (coe v0)
            (coe v1) (coe v2))
         (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.orC
d_orC_1650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_orC_1650 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_orC_1650 v10 v11
du_orC_1650 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_orC_1650 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.consT
d_consT_1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consT_1658 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_consT_1658 v10 v11
du_consT_1658 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consT_1658 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.once
d_once_1666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_once_1666 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_once_1666 v9 v10
du_once_1666 :: [Integer] -> Integer -> Bool
du_once_1666 v0 v1
  = coe
      eqInt (coe du_countN_898 (coe v1) (coe v0)) (coe (1 :: Integer))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.atH
d_atH_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_atH_1670 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_atH_1670 v10 v11 v12
du_atH_1670 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_atH_1670 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.fuse?
d_fuse'63'_1678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_fuse'63'_1678 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 v12 v13
  = du_fuse'63'_1678 v2 v3 v8 v9 v10 v11 v12 v13
du_fuse'63'_1678 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
du_fuse'63'_1678 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_regSig_410 (coe v1) (coe v6))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_inReg_958 (coe v0) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_once_1666 (coe v3) (coe v4))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v7)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.regO
d_regO_1688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_regO_1688 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_regSigL_414 (coe v3) (coe v11)
         (coe du_litsM_1292 (coe v10) (coe v12)))
      (coe
         d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
         (coe
            du_spillFor_1264 (coe v3) (coe v11)
            (coe du_litsM_1292 (coe v10) (coe v12)))
         (coe v12))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.orM
d_orM_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_1698 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
  = du_orM_1698 v11 v12
du_orM_1698 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_1698 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.flipS
d_flipS_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_flipS_1706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_flipS_1706 v10 v11 v12
du_flipS_1706 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_flipS_1706 v0 v1 v2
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.viaS
d_viaS_1716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_viaS_1716 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_viaS_1716 v10 v11 v12
du_viaS_1716 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_viaS_1716 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_flipS_1706 (coe v0) (coe v1) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.tagS
d_tagS_1728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagS_1728 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 v12 v13
            v14
  = du_tagS_1728 v2 v8 v9 v10 v11 v12 v13 v14
du_tagS_1728 ::
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_tagS_1728 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe eqInt (coe v5) (coe v7))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_once_1666 (coe v2) (coe v5))
            (coe du_inReg_958 (coe v0) (coe v1) (coe v6))))
      (coe
         du_viaS_1716 (coe v3) (coe v4)
         (coe
            du_cmpOfE_1634
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_sem_118
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v4)))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.pickL
d_pickL_1742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_1742 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
             v13
  = du_pickL_1742 v11 v12 v13
du_pickL_1742 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_1742 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.codeC
d_codeC_1752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_codeC_1752 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v14 v15
        -> coe
             d_seqC_1756 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v14) (coe v15)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v14 v15
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_jumpTo_1118 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v8) (coe v10) (coe v11) (coe v14) (coe v15))
             (coe v12)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v14 v15 v16 v17 v18
        -> coe
             du_brtC_1622 v2 v5 v6 v8 v11 v12 v14 v15 v17
             (coe
                du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v6) (coe v8) (coe v10) (coe v15) (coe v16))
             (coe
                du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v6) (coe v8) (coe v10) (coe v17) (coe v18))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      du_inRegsN_908 (coe v2)
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v14))
                   (coe
                      du_namesToRegs_1230 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v6) (coe v8) (coe v14))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v6)))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                      (coe
                         du_retOut_1534 (coe v2) (coe v6) (coe v8) (coe (0 :: Integer))
                         (coe v14))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3618 (coe v7)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe v12)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3624))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v12)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.litC
d_litC_1754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_litC_1754 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
            (coe du_once_1666 (coe v9) (coe v13))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe
               d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v13)
                  (coe v14))))
         (coe
            du_jumpTo_1118 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6) (coe v8) (coe v10) (coe v11) (coe v15)
            (coe v16)))
      (coe v12)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.seqC
d_seqC_1756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_seqC_1756 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = let v15
          = coe
              du_consT_1658
              (coe
                 d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v13))
              (coe
                 d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                 (coe v14)) in
    coe
      (case coe v13 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v16 v17 v18
           -> case coe v14 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v19 v20
                  -> case coe v19 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v21 v22 v23
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 du_fuse'63'_1678 (coe v2) (coe v3) (coe v8) (coe v9) (coe v16)
                                 (coe v17) (coe v21) (coe v22))
                              (coe
                                 d_fuseC_1772 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v21) (coe v22) (coe v23) (coe v20) (coe v14)
                                 (coe
                                    d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                    (coe
                                       du_atH_1670 (coe v16)
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788
                                          (coe du_gp_962 (coe v8) (coe v17)) (coe v18)))
                                    (coe
                                       du_spillFor_1264 (coe v3) (coe v21)
                                       (coe
                                          du_litsM_1292
                                          (coe
                                             du_atH_1670 (coe v16)
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788
                                                (coe du_gp_962 (coe v8) (coe v17)) (coe v18)))
                                          (coe v22)))
                                    (coe v22)))
                              (coe
                                 du_consT_1658
                                 (coe
                                    d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v13))
                                 (coe
                                    d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v14)))
                       _ -> coe v15
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v19 v20 v21 v22 v23
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v16) (coe v19))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_once_1666 (coe v9) (coe v16))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe du_inReg_958 (coe v2) (coe v8) (coe v17))
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_918
                                   (coe v3)))))
                       (coe
                          du_brtK_1556 (coe v5) (coe v11) (coe v12)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             (\ v24 v25 ->
                                coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614
                                     (coe
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'mem_842
                                        (coe du_gp_962 (coe v8) (coe v17)) (coe v18))
                                     (coe v24) (coe v25))))
                          (coe v20) (coe v22)
                          (coe
                             du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                             (coe v6) (coe v8) (coe v10) (coe v20) (coe v21))
                          (coe
                             du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                             (coe v6) (coe v8) (coe v10) (coe v22) (coe v23)))
                       (coe
                          du_consT_1658
                          (coe
                             d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v13))
                          (coe
                             d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v14)))
                _ -> coe v15
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v16 v17 v18
           -> case coe v16 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> case coe v18 of
                       _ | coe geqInt (coe v18) (coe (0 :: Integer)) ->
                           case coe v14 of
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v19 v20
                               -> case coe v19 of
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v21 v22 v23
                                      -> coe
                                           du_orC_1650
                                           (coe
                                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                              (coe
                                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                 (coe du_once_1666 (coe v9) (coe v17))
                                                 (coe
                                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326
                                                       v17 v22)
                                                    (coe
                                                       ltInt (coe v18)
                                                       (coe (2147483648 :: Integer)))))
                                              (coe
                                                 d_litM_1768 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v9) (coe v10) (coe v11) (coe v12)
                                                 (coe
                                                    du_atH_1670 (coe v17)
                                                    (coe
                                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                       (coe v18)))
                                                 (coe v21) (coe v22) (coe v23) (coe v20))
                                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                                           (coe
                                              du_consT_1658
                                              (coe
                                                 d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v9) (coe v13))
                                              (coe
                                                 d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                 (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)))
                                    _ -> coe v15
                             _ -> coe v15
                       _ -> coe v15
                _ -> coe v15
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v16 v17
           -> case coe v14 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v18 v19 v20 v21 v22
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v16) (coe v18))
                       (coe
                          d_litC_1754 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                          (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                          (coe v16) (coe v17)
                          (coe du_pickL_1742 (coe v17) (coe v19) (coe v21))
                          (coe du_pickL_1742 (coe v17) (coe v20) (coe v22)))
                       (coe
                          du_consT_1658
                          (coe
                             d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v13))
                          (coe
                             d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v14)))
                _ -> coe v15
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v16 v17 v18
           -> case coe v18 of
                (:) v19 v20
                  -> case coe v20 of
                       []
                         -> case coe v14 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v21 v22
                                -> case coe v21 of
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v23 v24
                                       -> coe
                                            du_orC_1650
                                            (coe
                                               du_orM_1698
                                               (coe
                                                  d_casedM_1762 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v12)
                                                  (\ v25 -> coe du_noMem_1394) (coe v16) (coe v17)
                                                  (coe v19) (coe v23) (coe v24) (coe v22))
                                               (coe
                                                  d_tagM_1764 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v12)
                                                  (\ v25 -> coe du_noMem_1394) (coe v17) (coe v23)
                                                  (coe v22)
                                                  (coe
                                                     du_tagS_1728 (coe v2) (coe v8) (coe v9)
                                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                                     (coe v16) (coe v19) (coe v23) (coe v24))))
                                            (coe
                                               du_consT_1658
                                               (coe
                                                  d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v13))
                                               (coe
                                                  d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)))
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v23 v24
                                       -> coe
                                            du_orC_1650
                                            (coe
                                               d_tagM_1764 (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                               (coe v10) (coe v11) (coe v12)
                                               (\ v25 -> coe du_noMem_1394) (coe v17) (coe v23)
                                               (coe v22)
                                               (coe
                                                  du_tagS_1728 (coe v2) (coe v8) (coe v9)
                                                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                                  (coe v16) (coe v19) (coe v23) (coe v24)))
                                            (coe
                                               du_consT_1658
                                               (coe
                                                  d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v13))
                                               (coe
                                                  d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3)
                                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                  (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)))
                                     _ -> coe v15
                              _ -> coe v15
                       _ -> coe v15
                _ -> coe v15
         _ -> coe v15)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.cmpM
d_cmpM_1758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_cmpM_1758 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20 v21 v22 v23
  = coe
      du_cmpC_1760 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v8) (coe v10) (coe v11) (coe v12)
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe eqInt (coe v16) (coe v18))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe eqInt (coe v17) (coe v19))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe du_once_1666 (coe v9) (coe v16))
                  (coe du_once_1666 (coe v9) (coe v17)))))
         (coe
            du_cmpOfE_1634
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_sem_118
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v14))))
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      (coe
         d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v13)
         (coe du_spillRegs_1262) (coe v15))
      (coe v20) (coe v21) (coe v22) (coe v23)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.cmpC
d_cmpC_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_cmpC_1760 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 ~v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18
  = du_cmpC_1760
      v0 v1 v2 v3 v4 v5 v6 v8 v10 v11 v12 v13 v14 v15 v16 v17 v18
du_cmpC_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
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
du_cmpC_1760 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16
  = let v17 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v11 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
           -> case coe v12 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
                  -> case coe v19 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
                         -> case coe v21 of
                              (:) v22 v23
                                -> case coe v22 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v24
                                       -> case coe v23 of
                                            (:) v25 v26
                                              -> case coe v26 of
                                                   []
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             du_brtK_1556 (coe v5) (coe v9)
                                                             (coe v10) (coe v20)
                                                             (coe
                                                                du_brc_1638 (coe v18) (coe v24)
                                                                (coe v25))
                                                             (coe v13) (coe v15)
                                                             (coe
                                                                du_movesTo_1104 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v4) (coe v6)
                                                                (coe v7) (coe v8) (coe v13)
                                                                (coe v14))
                                                             (coe
                                                                du_movesTo_1104 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v4) (coe v6)
                                                                (coe v7) (coe v8) (coe v15)
                                                                (coe v16)))
                                                   _ -> coe v17
                                            _ -> coe v17
                                     _ -> coe v17
                              _ -> coe v17
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v17
         _ -> coe v17)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.casedM
d_casedM_1762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_casedM_1762 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18 v19
  = let v20 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v19 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v21 v22 v23 v24 v25
           -> coe
                d_cmpM_1758 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
                (coe v21) (coe v22) (coe v23) (coe v24) (coe v25)
         _ -> coe v20)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.tagM
d_tagM_1764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagM_1764 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
        -> coe
             d_tagR_1766 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v18) (coe v14) (coe v15) (coe v16)
             (coe
                d_regO_1688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v13) (coe v18) (coe v14))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.tagR
d_tagR_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagR_1766 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                du_consT_1658
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_vopReg_1396 (coe v2) (coe v6) (coe v8) (coe v13) (coe v14)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                      (coe v17))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_852
                            (coe du_gp_962 (coe v8) (coe v15))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v16)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.litM
d_litM_1768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_litM_1768 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = let v18
          = d_regM_1770
              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)
              (coe v15) (coe v16) (coe v17)
              (coe
                 d_regO_1688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v13) (coe v14)
                 (coe v15)) in
    coe
      (case coe v16 of
         (:) v19 v20
           -> case coe v20 of
                []
                  -> case coe v17 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v21 v22
                         -> case coe v21 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v23 v24
                                -> coe
                                     du_orM_1698
                                     (coe
                                        d_casedM_1762 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v19)
                                        (coe v23) (coe v24) (coe v22))
                                     (coe
                                        du_orM_1698
                                        (coe
                                           d_tagM_1764 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                           (coe v11) (coe v12) (coe v13) (coe v15) (coe v23)
                                           (coe v22)
                                           (coe
                                              du_tagS_1728 (coe v2) (coe v8) (coe v9)
                                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                              (coe v14) (coe v19) (coe v23) (coe v24)))
                                        (coe
                                           d_regM_1770 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                           (coe v11) (coe v12) (coe v14) (coe v15) (coe v16)
                                           (coe v17)
                                           (coe
                                              d_regO_1688 (coe v0) (coe v1) (coe v2) (coe v3)
                                              (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                              (coe v13) (coe v14) (coe v15))))
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v23 v24
                                -> coe
                                     du_orM_1698
                                     (coe
                                        d_tagM_1764 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v12) (coe v13) (coe v15) (coe v23) (coe v22)
                                        (coe
                                           du_tagS_1728 (coe v2) (coe v8) (coe v9)
                                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v14)
                                           (coe v19) (coe v23) (coe v24)))
                                     (coe
                                        d_regM_1770 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                        (coe v11) (coe v12) (coe v14) (coe v15) (coe v16) (coe v17)
                                        (coe
                                           d_regO_1688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v13)
                                           (coe v14) (coe v15)))
                              _ -> coe v18
                       _ -> coe v18
                _ -> coe v18
         _ -> coe v18)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.regM
d_regM_1770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_regM_1770 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = let v18 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v15 of
         (:) v19 v20
           -> case coe v20 of
                []
                  -> case coe v17 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v21
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 du_consT_1658
                                 (coe
                                    du_vopReg_1396 (coe v2) (coe v6) (coe v8) (coe v13) (coe v14)
                                    (coe v15) (coe v17))
                                 (coe
                                    d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v16)))
                       _ -> coe v18
                _ -> coe v18
         _ -> coe v18)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.fuseC
d_fuseC_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_fuseC_1772 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18 v19
  = let v20
          = coe
              du_consT_1658
              (coe
                 d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v13))
              (coe
                 d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                 (coe v18)) in
    coe
      (case coe v16 of
         (:) v21 v22
           -> case coe v22 of
                []
                  -> case coe v19 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v23
                         -> coe
                              du_consT_1658
                              (coe
                                 du_vopReg_1396 (coe v2) (coe v6) (coe v8) (coe v14) (coe v15)
                                 (coe v16) (coe v19))
                              (coe
                                 d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v17))
                       _ -> coe v20
                _ -> coe v20
         _ -> coe v20)
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.paramsAt
d_paramsAt_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_paramsAt_2276 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_paramsAt_2276 v10 v11
du_paramsAt_2276 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_paramsAt_2276 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_2276 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.blocksC
d_blocksC_2290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_blocksC_2290 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      [] -> coe v13
      (:) v14 v15
        -> coe
             du_blockStep_2312 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
             (coe v15)
             (coe
                d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                (coe addInt (coe (1 :: Integer)) (coe v11)) (coe v12)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v14)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun._.blockStep
d_blockStep_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_blockStep_2312 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 ~v11 ~v12 ~v13
                 ~v14 v15 v16 v17 v18
  = du_blockStep_2312 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v15 v16 v17 v18
du_blockStep_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_blockStep_2312 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3608
                   (coe du_lab_1012 (coe v5) (coe v11))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v14)
                (coe
                   d_blocksC_2290 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                   (coe addInt (coe (1 :: Integer)) (coe v11)) (coe v15) (coe v12)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.bodyC
d_bodyC_2324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bodyC_2324 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_bodyB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v10))
      (coe
         du_paramsAt_2276
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v10)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v10))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun._.bodyE
d_bodyE_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bodyE_2332 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13
  = du_bodyE_2332 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13
du_bodyE_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bodyE_2332 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v13)
             (coe
                d_blocksC_2290 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                (coe (0 :: Integer)) (coe v14) (coe v11))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun._.bodyB
d_bodyB_2342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bodyB_2342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13
  = du_bodyB_2342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13
du_bodyB_2342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bodyB_2342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_bodyE_2332 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe v10)
      (coe
         d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe (0 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v10) (coe v12))
-- Once.LinCore.VCode.Compile.Emit.EmitH.InFun.paramsIn
d_paramsIn_2350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_paramsIn_2350 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
  = du_paramsIn_2350 v2 v6 v8 v10 v11
du_paramsIn_2350 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_paramsIn_2350 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_into_980 (coe v0) (coe v1) (coe v2) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3674
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3))))
             (coe
                du_paramsIn_2350 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.bufOf
d_bufOf_2360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_2360 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_bufOf_2360 v5
du_bufOf_2360 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_2360 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_862 (coe v0)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.colA
d_colA_2364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_colA_2364 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_colA_2364 v5 v6
du_colA_2364 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
du_colA_2364 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Emit.EmitH.litAt
d_litAt_2370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
d_litAt_2370 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_litAt_2370 v5 v6 v7 v8
du_litAt_2370 ::
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
du_litAt_2370 v0 v1 v2 v3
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
                  coe (coe du_litAt_2370 (coe v0) (coe v1) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.slots
d_slots_2396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) -> [Integer] -> Integer
d_slots_2396 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_slots_2396 v5 v6
du_slots_2396 :: (Integer -> Bool) -> [Integer] -> Integer
du_slots_2396 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_slots_2396 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0 v2)
                (coe (0 :: Integer)) (coe (1 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.placed
d_placed_2406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
d_placed_2406 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_placed_2406 v3 v5 v6 v7 v8
du_placed_2406 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
du_placed_2406 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe du_slots_2396 (coe v1) (coe v4))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_934 v0
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v2))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v2))
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)) v3)
         (coe (0 :: Integer)) (coe (2 :: Integer)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.brNext
d_brNext_2416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_brNext_2416 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_brNext_2416 v5
du_brNext_2416 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_brNext_2416 v0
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.quietL
d_quietL_2434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quietL_2434 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_quietL_2434 v3 v5 v6 v7 v8 v9 v10
du_quietL_2434 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quietL_2434 v0 v1 v2 v3 v4 v5 v6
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
                                                (coe du_brNext_2416 (coe v6)))
                                             (coe
                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_920
                                                   (coe v0))
                                                (coe
                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                   (coe
                                                      du_regSigL_414 (coe v0) (coe v4)
                                                      (coe
                                                         du_litAt_2370 (coe v10) (coe v11)
                                                         (coe v5)))
                                                   (coe
                                                      du_placed_2406 (coe v0)
                                                      (coe
                                                         (\ v12 ->
                                                            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                                              (coe eqInt (coe v12) (coe v10))
                                                              (coe v2 v12)))
                                                      (coe v4)
                                                      (coe
                                                         du_litAt_2370 (coe v10) (coe v11) (coe v5))
                                                      (coe v5)))))))
                              _ -> coe v7
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.Emit.EmitH.quiet
d_quiet_2464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quiet_2464 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_quiet_2464 v3 v5 v6 v7 v8
du_quiet_2464 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quiet_2464 v0 v1 v2 v3 v4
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
                                           du_placed_2406 (coe v0) (coe v2) (coe v8)
                                           (coe
                                              (\ v13 ->
                                                 coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                                           (coe v9)))
                                     (coe
                                        du_quietL_2434 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                                        (coe v9) (coe v7))
                              _ -> coe v5
                       _ -> coe v5
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitH.writesAt
d_writesAt_2490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_writesAt_2490 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writesAt_2490 v2 v3 v4 v5 v6 v7
du_writesAt_2490 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_writesAt_2490 v0 v1 v2 v3 v4 v5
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
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_928 (coe v1))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v9 v10 v11
                  -> coe v2 v9
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v9 v10 v11 v12
                  -> coe v0
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v9 v10 v11
                  -> coe v2 v9
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.Emit.EmitH.allocOf
d_allocOf_2548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocOf_2548 v0 ~v1 v2 v3 v4 v5 = du_allocOf_2548 v0 v2 v3 v4 v5
du_allocOf_2548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocOf_2548 v0 v1 v2 v3 v4
  = coe
      du_allocU_2556 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_usesF_890 (coe v4)) (coe v4)
-- Once.LinCore.VCode.Compile.Emit.EmitH._.allocU
d_allocU_2556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocU_2556 v0 ~v1 v2 v3 v4 ~v5 v6 v7
  = du_allocU_2556 v0 v2 v3 v4 v6 v7
du_allocU_2556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocU_2556 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_allocV_276 (coe v0)
      (coe v1)
      (coe
         du_writesAt_2490 (coe v1) (coe v2) (coe v3)
         (coe (\ v6 v7 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         (\ v6 ->
            coe
              du_writesAt_2490 (coe v1) (coe v2) (coe v3)
              (coe du_quiet_2464 (coe v2) (coe v4) (coe v6))))
      (coe v5)
-- Once.LinCore.VCode.Compile.Emit.EmitH.colOf
d_colOf_2568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
d_colOf_2568 v0 ~v1 v2 v3 v4 v5 = du_colOf_2568 v0 v2 v3 v4 v5
du_colOf_2568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
du_colOf_2568 v0 v1 v2 v3 v4
  = coe
      du_colA_2364
      (coe du_allocOf_2548 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Emit.EmitH.frameless
d_frameless_2572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_frameless_2572 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_frameless_2572 v5
du_frameless_2572 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
du_frameless_2572 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3682 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v1
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3684 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3704
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3710 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3620 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Emit.EmitH.pushesV
d_pushesV_2574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesV_2574 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pushesV_2574 v5
du_pushesV_2574 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesV_2574 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_pushesV_2574 (coe v3) in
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.pushesF
d_pushesF_2604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_pushesF_2604 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pushesF_2604 v5
du_pushesF_2604 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_pushesF_2604 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe du_pushesV_2574)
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
-- Once.LinCore.VCode.Compile.Emit.EmitH.fits
d_fits_2608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_fits_2608 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe du_pushesF_2604 (coe v5)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18 (coe du_frameless_2572)
         (coe
            d_bodyC_2324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v5))
            (coe (0 :: Integer)) (coe (0 :: Integer))
            (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5))
            (coe du_usesF_890 (coe v5)) (coe v5)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.pickLoop
d_pickLoop_2616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoop_2616 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v6)
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_all_18
                (coe d_fits_2608 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
                (coe v6))
             (coe v6)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.pickLoops
d_pickLoops_2626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoops_2626 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      [] -> coe v5
      (:) v7 v8
        -> case coe v6 of
             [] -> coe v5
             (:) v9 v10
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_pickLoop_2616 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v7) (coe v9))
                    (coe
                       d_pickLoops_2626 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v8) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.saveIf
d_saveIf_2642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_saveIf_2642 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_saveIf_2642 v5 v6
du_saveIf_2642 ::
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_saveIf_2642 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3680
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3702
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3672 (coe v1)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.alignOf
d_alignOf_2652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_alignOf_2652 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_alignOf_2652 v3 v5 v6
du_alignOf_2652 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_alignOf_2652 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2)))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_align'45'1_926 (coe v0))
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.bare
d_bare_2656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bare_2656 v0 v1 v2 v3 v4 ~v5 v6 = du_bare_2656 v0 v1 v2 v3 v4 v6
du_bare_2656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_bare_2656 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_pushesF_2604 (coe v5))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_inRegsN_908 (coe v2) (coe du_retsF_934 (coe v5)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_inRegsN_908 (coe v2)
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v5))))
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18 (coe du_frameless_2572)
               (coe
                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                  (coe
                     du_regsToNames_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe (0 :: Integer))
                     (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v5)))
                  (coe
                     d_bodyC_2324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v5))
                     (coe (0 :: Integer)) (coe (0 :: Integer))
                     (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5))
                     (coe du_usesF_890 (coe v5)) (coe v5))))))
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.frOf
d_frOf_2660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frOf_2660 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_bare_2656 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.FrameSize.d_round_32
         (coe du_alignOf_2652 (coe v3) (coe v5) (coe v6))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v6))
         (coe
            addInt
            (coe addInt (coe (1 :: Integer)) (coe du_bufOf_2360 (coe v6)))
            (coe
               MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
               (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe du_allocOf_2548 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6)))
                  (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (1 :: Integer) v2))
               v2)))
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.funC
d_funC_2664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_funC_2664 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3616
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe
               d_frOf_2660 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_saveIf_2642
            (coe du_inRegsN_908 (coe v2) (coe du_retsF_934 (coe v6)))
            (coe du_bufOf_2360 (coe v6)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
               (coe
                  du_inRegsN_908 (coe v2)
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
               (coe
                  du_regsToNames_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe du_bufOf_2360 (coe v6))
                  (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6)))
               (coe
                  du_paramsIn_2350 (coe v2) (coe du_bufOf_2360 (coe v6))
                  (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
                  (coe (0 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v6))))
            (coe
               d_bodyC_2324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
               (coe du_bufOf_2360 (coe v6))
               (coe
                  d_frOf_2660 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6))
               (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
               (coe du_usesF_890 (coe v6)) (coe v6))))
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.funsC
d_funsC_2668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_funsC_2668 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_funC_2664 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v7))
             (coe
                d_funsC_2668 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Emit.EmitH.Prog.progC
d_progC_2674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_progC_2674 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3622
            (coe
               d_frOf_2660 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_3656)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            d_bodyC_2324 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6))
            (coe du_bufOf_2360 (coe v6))
            (coe
               d_frOf_2660 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6))
            (coe du_colOf_2568 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6))
            (coe du_usesF_890 (coe v6)) (coe v6))
         (coe
            d_funsC_2668 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v7)))
-- Once.LinCore.VCode.Compile.Emit.Emit.Kind
d_Kind_2692 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.Emit.Emit.Loc
d_Loc_2694 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.Emit.Emit.allM
d_allM_2696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allM_2696 ~v0 ~v1 ~v2 ~v3 = du_allM_2696
du_allM_2696 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_allM_2696 = coe du_allM_612
-- Once.LinCore.VCode.Compile.Emit.Emit.allocOf
d_allocOf_2698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocOf_2698 v0 ~v1 v2 v3 = du_allocOf_2698 v0 v2 v3
du_allocOf_2698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocOf_2698 v0 v1 v2
  = coe du_allocOf_2548 (coe v0) (coe v1) (coe v2) (coe (\ v3 -> v1))
-- Once.LinCore.VCode.Compile.Emit.Emit.backL
d_backL_2700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
d_backL_2700 ~v0 ~v1 ~v2 ~v3 = du_backL_2700
du_backL_2700 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> T_Loc_420
du_backL_2700 = coe du_backL_590
-- Once.LinCore.VCode.Compile.Emit.Emit.brNext
d_brNext_2702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_brNext_2702 ~v0 ~v1 ~v2 ~v3 = du_brNext_2702
du_brNext_2702 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_brNext_2702 = coe du_brNext_2416
-- Once.LinCore.VCode.Compile.Emit.Emit.bufI
d_bufI_2704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_2704 ~v0 ~v1 ~v2 ~v3 = du_bufI_2704
du_bufI_2704 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_bufI_2704 = coe du_bufI_796
-- Once.LinCore.VCode.Compile.Emit.Emit.bufOf
d_bufOf_2706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_2706 ~v0 ~v1 ~v2 ~v3 = du_bufOf_2706
du_bufOf_2706 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_2706 = coe du_bufOf_2360
-- Once.LinCore.VCode.Compile.Emit.Emit.colA
d_colA_2708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_colA_2708 ~v0 ~v1 ~v2 ~v3 = du_colA_2708
du_colA_2708 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
du_colA_2708 = coe du_colA_2364
-- Once.LinCore.VCode.Compile.Emit.Emit.colOf
d_colOf_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
d_colOf_2710 v0 ~v1 v2 v3 = du_colOf_2710 v0 v2 v3
du_colOf_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
du_colOf_2710 v0 v1 v2
  = coe du_colOf_2568 (coe v0) (coe v1) (coe v2) (coe (\ v3 -> v1))
-- Once.LinCore.VCode.Compile.Emit.Emit.countN
d_countN_2712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  Integer -> [Integer] -> Integer
d_countN_2712 ~v0 ~v1 ~v2 ~v3 = du_countN_2712
du_countN_2712 :: Integer -> [Integer] -> Integer
du_countN_2712 = coe du_countN_898
-- Once.LinCore.VCode.Compile.Emit.Emit.eqLoc
d_eqLoc_2714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> T_Loc_420 -> Bool
d_eqLoc_2714 ~v0 ~v1 ~v2 ~v3 = du_eqLoc_2714
du_eqLoc_2714 :: T_Loc_420 -> T_Loc_420 -> Bool
du_eqLoc_2714 = coe du_eqLoc_428
-- Once.LinCore.VCode.Compile.Emit.Emit.fits
d_fits_2716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_fits_2716 v0 v1 v2 v3
  = coe
      d_fits_2608 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.frameless
d_frameless_2718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_frameless_2718 ~v0 ~v1 ~v2 ~v3 = du_frameless_2718
du_frameless_2718 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
du_frameless_2718 = coe du_frameless_2572
-- Once.LinCore.VCode.Compile.Emit.Emit.inMs
d_inMs_2720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
d_inMs_2720 ~v0 ~v1 ~v2 ~v3 = du_inMs_2720
du_inMs_2720 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420 -> Bool
du_inMs_2720 = coe du_inMs_650
-- Once.LinCore.VCode.Compile.Emit.Emit.inRegsN
d_inRegsN_2722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  Integer -> Bool
d_inRegsN_2722 ~v0 ~v1 v2 ~v3 = du_inRegsN_2722 v2
du_inRegsN_2722 :: Integer -> Integer -> Bool
du_inRegsN_2722 v0 = coe du_inRegsN_908 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.inlOp
d_inlOp_2724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inlOp_2724 ~v0 ~v1 ~v2 v3 = du_inlOp_2724 v3
du_inlOp_2724 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inlOp_2724 v0 = coe du_inlOp_380 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.isLo
d_isLo_2726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> Bool
d_isLo_2726 ~v0 ~v1 ~v2 ~v3 = du_isLo_2726
du_isLo_2726 :: T_Loc_420 -> Bool
du_isLo_2726 = coe du_isLo_656
-- Once.LinCore.VCode.Compile.Emit.Emit.kind
d_kind_2734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
d_kind_2734 ~v0 ~v1 ~v2 ~v3 = du_kind_2734
du_kind_2734 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_384
du_kind_2734 v0 v1 = coe du_kind_394 v1
-- Once.LinCore.VCode.Compile.Emit.Emit.litAt
d_litAt_2736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
d_litAt_2736 ~v0 ~v1 ~v2 ~v3 = du_litAt_2736
du_litAt_2736 ::
  Integer -> Integer -> [Integer] -> Integer -> Maybe Integer
du_litAt_2736 = coe du_litAt_2370
-- Once.LinCore.VCode.Compile.Emit.Emit.loOK
d_loOK_2740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_loOK_2740 ~v0 ~v1 ~v2 ~v3 = du_loOK_2740
du_loOK_2740 ::
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_loOK_2740 = coe du_loOK_658
-- Once.LinCore.VCode.Compile.Emit.Emit.maxN
d_maxN_2746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] -> Integer
d_maxN_2746 ~v0 ~v1 ~v2 ~v3 = du_maxN_2746
du_maxN_2746 :: [Integer] -> Integer
du_maxN_2746 = coe du_maxN_678
-- Once.LinCore.VCode.Compile.Emit.Emit.moveL
d_moveL_2748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_moveL_2748 ~v0 ~v1 ~v2 ~v3 = du_moveL_2748
du_moveL_2748 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_moveL_2748 = coe du_moveL_474
-- Once.LinCore.VCode.Compile.Emit.Emit.movesL
d_movesL_2750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesL_2750 ~v0 ~v1 ~v2 ~v3 = du_movesL_2750
du_movesL_2750 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_movesL_2750 = coe du_movesL_576
-- Once.LinCore.VCode.Compile.Emit.Emit.namesI
d_namesI_2752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_namesI_2752 ~v0 ~v1 ~v2 ~v3 = du_namesI_2752
du_namesI_2752 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_namesI_2752 = coe du_namesI_684
-- Once.LinCore.VCode.Compile.Emit.Emit.pairStep
d_pairStep_2754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairStep_2754 ~v0 ~v1 ~v2 ~v3 = du_pairStep_2754
du_pairStep_2754 ::
  T_Loc_420 ->
  T_Loc_420 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairStep_2754 = coe du_pairStep_466
-- Once.LinCore.VCode.Compile.Emit.Emit.pick
d_pick_2756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick_2756 ~v0 ~v1 ~v2 ~v3 = du_pick_2756
du_pick_2756 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick_2756 = coe du_pick_510
-- Once.LinCore.VCode.Compile.Emit.Emit.pickLoop
d_pickLoop_2758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoop_2758 v0 v1 v2 v3
  = coe
      d_pickLoop_2616 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.pickLoops
d_pickLoops_2760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_pickLoops_2760 v0 v1 v2 v3
  = coe
      d_pickLoops_2626 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.placed
d_placed_2762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
d_placed_2762 ~v0 ~v1 ~v2 v3 = du_placed_2762 v3
du_placed_2762 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
du_placed_2762 v0 = coe du_placed_2406 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.pmGo
d_pmGo_2764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmGo_2764 v0 v1 v2 v3
  = coe
      d_pmGo_534 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.pmOK
d_pmOK_2766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_pmOK_2766 ~v0 ~v1 ~v2 ~v3 = du_pmOK_2766
du_pmOK_2766 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_pmOK_2766 = coe du_pmOK_664
-- Once.LinCore.VCode.Compile.Emit.Emit.pmSeq
d_pmSeq_2768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmSeq_2768 v0 v1 v2 v3
  = coe
      d_pmSeq_572 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.pmStep
d_pmStep_2770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmStep_2770 v0 v1 v2 v3
  = coe
      d_pmStep_536 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.pureE
d_pureE_2772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_2772 ~v0 ~v1 ~v2 ~v3 = du_pureE_2772
du_pureE_2772 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_2772 v0 v1 = coe du_pureE_406 v1
-- Once.LinCore.VCode.Compile.Emit.Emit.pushesF
d_pushesF_2774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_pushesF_2774 ~v0 ~v1 ~v2 ~v3 = du_pushesF_2774
du_pushesF_2774 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_pushesF_2774 = coe du_pushesF_2604
-- Once.LinCore.VCode.Compile.Emit.Emit.pushesV
d_pushesV_2776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesV_2776 ~v0 ~v1 ~v2 ~v3 = du_pushesV_2776
du_pushesV_2776 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesV_2776 = coe du_pushesV_2574
-- Once.LinCore.VCode.Compile.Emit.Emit.quiet
d_quiet_2778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quiet_2778 ~v0 ~v1 ~v2 v3 = du_quiet_2778 v3
du_quiet_2778 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quiet_2778 v0 = coe du_quiet_2464 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.quietL
d_quietL_2780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quietL_2780 ~v0 ~v1 ~v2 v3 = du_quietL_2780 v3
du_quietL_2780 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quietL_2780 v0 = coe du_quietL_2434 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.rdOK
d_rdOK_2782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_rdOK_2782 ~v0 ~v1 ~v2 ~v3 = du_rdOK_2782
du_rdOK_2782 ::
  (T_Loc_420 -> T_Loc_420) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_rdOK_2782 = coe du_rdOK_632
-- Once.LinCore.VCode.Compile.Emit.Emit.readBy
d_readBy_2784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readBy_2784 ~v0 ~v1 ~v2 ~v3 = du_readBy_2784
du_readBy_2784 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_readBy_2784 = coe du_readBy_500
-- Once.LinCore.VCode.Compile.Emit.Emit.redirect
d_redirect_2786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_redirect_2786 ~v0 ~v1 ~v2 ~v3 = du_redirect_2786
du_redirect_2786 ::
  T_Loc_420 ->
  T_Loc_420 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_redirect_2786 = coe du_redirect_524
-- Once.LinCore.VCode.Compile.Emit.Emit.regK
d_regK_2788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Kind_384 -> Bool
d_regK_2788 ~v0 ~v1 ~v2 ~v3 = du_regK_2788
du_regK_2788 :: T_Kind_384 -> Bool
du_regK_2788 = coe du_regK_408
-- Once.LinCore.VCode.Compile.Emit.Emit.regSig
d_regSig_2790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_regSig_2790 ~v0 ~v1 ~v2 v3 = du_regSig_2790 v3
du_regSig_2790 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_regSig_2790 v0 = coe du_regSig_410 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.regSigL
d_regSigL_2792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
d_regSigL_2792 ~v0 ~v1 ~v2 v3 = du_regSigL_2792 v3
du_regSigL_2792 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> Bool
du_regSigL_2792 v0 = coe du_regSigL_414 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.retsC
d_retsC_2794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_2794 ~v0 ~v1 ~v2 ~v3 = du_retsC_2794
du_retsC_2794 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_2794 = coe du_retsC_912
-- Once.LinCore.VCode.Compile.Emit.Emit.retsF
d_retsF_2796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_2796 ~v0 ~v1 ~v2 ~v3 = du_retsF_2796
du_retsF_2796 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_2796 = coe du_retsF_934
-- Once.LinCore.VCode.Compile.Emit.Emit.saveIf
d_saveIf_2798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_saveIf_2798 ~v0 ~v1 ~v2 ~v3 = du_saveIf_2798
du_saveIf_2798 ::
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_saveIf_2798 = coe du_saveIf_2642
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeBs
d_sizeBs_2800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_2800 ~v0 ~v1 ~v2 ~v3 = du_sizeBs_2800
du_sizeBs_2800 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_2800 = coe du_sizeBs_850
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeC
d_sizeC_2802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_2802 ~v0 ~v1 ~v2 ~v3 = du_sizeC_2802
du_sizeC_2802 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_2802 = coe du_sizeC_826
-- Once.LinCore.VCode.Compile.Emit.Emit.sizeF
d_sizeF_2804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_2804 ~v0 ~v1 ~v2 ~v3 = du_sizeF_2804
du_sizeF_2804 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_2804 = coe du_sizeF_862
-- Once.LinCore.VCode.Compile.Emit.Emit.slots
d_slots_2806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Integer -> Bool) -> [Integer] -> Integer
d_slots_2806 ~v0 ~v1 ~v2 ~v3 = du_slots_2806
du_slots_2806 :: (Integer -> Bool) -> [Integer] -> Integer
du_slots_2806 = coe du_slots_2396
-- Once.LinCore.VCode.Compile.Emit.Emit.srcOf
d_srcOf_2808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_srcOf_2808 ~v0 ~v1 ~v2 ~v3 = du_srcOf_2808
du_srcOf_2808 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_srcOf_2808 = coe du_srcOf_622
-- Once.LinCore.VCode.Compile.Emit.Emit.stepB
d_stepB_2810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
d_stepB_2810 ~v0 ~v1 ~v2 ~v3 = du_stepB_2810
du_stepB_2810 :: T_Loc_420 -> T_Loc_420 -> T_Loc_420 -> T_Loc_420
du_stepB_2810 = coe du_stepB_582
-- Once.LinCore.VCode.Compile.Emit.Emit.tgtOf
d_tgtOf_2812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_tgtOf_2812 ~v0 ~v1 ~v2 ~v3 = du_tgtOf_2812
du_tgtOf_2812 ::
  T_Loc_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_tgtOf_2812 = coe du_tgtOf_602
-- Once.LinCore.VCode.Compile.Emit.Emit.tmpL
d_tmpL_2814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
d_tmpL_2814 ~v0 ~v1 ~v2 ~v3 = du_tmpL_2814
du_tmpL_2814 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_420
du_tmpL_2814 = coe du_tmpL_454
-- Once.LinCore.VCode.Compile.Emit.Emit.usesC
d_usesC_2816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesC_2816 ~v0 ~v1 ~v2 ~v3 = du_usesC_2816
du_usesC_2816 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesC_2816 = coe du_usesC_868
-- Once.LinCore.VCode.Compile.Emit.Emit.usesF
d_usesF_2818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_usesF_2818 ~v0 ~v1 ~v2 ~v3 = du_usesF_2818
du_usesF_2818 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_usesF_2818 = coe du_usesF_890
-- Once.LinCore.VCode.Compile.Emit.Emit.wordsB
d_wordsB_2820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsB_2820 ~v0 ~v1 ~v2 ~v3 = du_wordsB_2820
du_wordsB_2820 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsB_2820 = coe du_wordsB_398
-- Once.LinCore.VCode.Compile.Emit.Emit.writesAt
d_writesAt_2822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_writesAt_2822 ~v0 ~v1 v2 v3 = du_writesAt_2822 v2 v3
du_writesAt_2822 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_writesAt_2822 v0 v1
  = coe du_writesAt_2490 (coe v0) (coe v1) (coe (\ v2 -> v0))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.Mem′
d_Mem'8242'_2826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> [Integer] -> ()
d_Mem'8242'_2826 = erased
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.ansC
d_ansC_2828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_ansC_2828 ~v0 ~v1 ~v2 ~v3 = du_ansC_2828
du_ansC_2828 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_ansC_2828 v0 v1 v2 v3 v4 v5 v6 = coe du_ansC_1136 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.areaIf
d_areaIf_2830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_areaIf_2830 ~v0 ~v1 ~v2 ~v3 = du_areaIf_2830
du_areaIf_2830 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_areaIf_2830 v0 v1 v2 v3 v4 v5 = coe du_areaIf_1160 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.argC
d_argC_2832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_argC_2832 ~v0 ~v1 v2 ~v3 = du_argC_2832 v2
du_argC_2832 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_argC_2832 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_argC_1128 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.atH
d_atH_2834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_atH_2834 ~v0 ~v1 ~v2 ~v3 = du_atH_2834
du_atH_2834 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_atH_2834 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_atH_1670 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.base
d_base_2836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_2836 ~v0 ~v1 v2 ~v3 = du_base_2836 v2
du_base_2836 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_2836 v0 v1 v2 v3 v4 v5 v6
  = coe du_base_1008 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.blocksC
d_blocksC_2838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_blocksC_2838 v0 v1 v2 v3
  = coe
      d_blocksC_2290 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bodyC
d_bodyC_2840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bodyC_2840 v0 v1 v2 v3
  = coe
      d_bodyC_2324 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.br
d_br_2842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_br_2842 ~v0 ~v1 v2 ~v3 = du_br_2842 v2
du_br_2842 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_br_2842 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_br_1548 (coe v0) v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brc
d_brc_2844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_brc_2844 ~v0 ~v1 ~v2 ~v3 = du_brc_2844
du_brc_2844 ::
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_brc_2844 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe du_brc_1638 v5 v6 v7 v8 v9
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brtC
d_brtC_2846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtC_2846 ~v0 ~v1 v2 ~v3 = du_brtC_2846 v2
du_brtC_2846 ::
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtC_2846 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_brtC_1622 (coe v0) v1 v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.brtK
d_brtK_2848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtK_2848 ~v0 ~v1 ~v2 ~v3 = du_brtK_2848
du_brtK_2848 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  (Bool ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtK_2848 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe du_brtK_1556 v0 v5 v6 v7 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufMoves
d_bufMoves_2850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bufMoves_2850 ~v0 ~v1 v2 ~v3 = du_bufMoves_2850 v2
du_bufMoves_2850 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bufMoves_2850 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_bufMoves_1090 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufPairs
d_bufPairs_2852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bufPairs_2852 ~v0 ~v1 ~v2 ~v3 = du_bufPairs_2852
du_bufPairs_2852 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bufPairs_2852 v0 v1 v2 v3 v4 v5 v6 = coe du_bufPairs_1202 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.bufToRegs
d_bufToRegs_2854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_bufToRegs_2854 ~v0 ~v1 ~v2 ~v3 = du_bufToRegs_2854
du_bufToRegs_2854 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_bufToRegs_2854 v0 v1 v2 v3 v4 v5 v6
  = coe du_bufToRegs_1216 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callArea
d_callArea_2856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callArea_2856 ~v0 ~v1 v2 ~v3 = du_callArea_2856 v2
du_callArea_2856 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_callArea_2856 v0 v1 v2 v3 v4 v5 v6
  = coe du_callArea_1162 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callBack
d_callBack_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callBack_2858 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_callBack_1244 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v10 -> v2)) v5 v7 v9
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.callPass
d_callPass_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_callPass_2860 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_callPass_1238 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v11 -> v2)) v5 v7 v9 v10
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.casedM
d_casedM_2862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_casedM_2862 v0 v1 v2 v3
  = coe
      d_casedM_1762 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpC
d_cmpC_2864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_cmpC_2864 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = coe
      du_cmpC_1760 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v18 -> v2)) v4 v5 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpM
d_cmpM_2866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_cmpM_2866 v0 v1 v2 v3
  = coe
      d_cmpM_1758 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.cmpOfE
d_cmpOfE_2868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
d_cmpOfE_2868 ~v0 ~v1 ~v2 ~v3 = du_cmpOfE_2868
du_cmpOfE_2868 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
du_cmpOfE_2868 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_cmpOfE_1634 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.codeC
d_codeC_2870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_codeC_2870 v0 v1 v2 v3
  = coe
      d_codeC_1752 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.consR
d_consR_2872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_2872 ~v0 ~v1 ~v2 ~v3 = du_consR_2872
du_consR_2872 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_2872 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_consR_1270 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.consT
d_consT_2874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consT_2874 ~v0 ~v1 ~v2 ~v3 = du_consT_2874
du_consT_2874 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consT_2874 v0 v1 v2 v3 v4 v5 v6 = coe du_consT_1658 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.differ
d_differ_2876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_2876 ~v0 ~v1 v2 ~v3 = du_differ_2876 v2
du_differ_2876 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_2876 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_differ_1072 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.dropSame
d_dropSame_2878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_dropSame_2878 ~v0 ~v1 ~v2 ~v3 = du_dropSame_2878
du_dropSame_2878 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_dropSame_2878 v0 v1 v2 v3 v4 v5 = coe du_dropSame_1186 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.flipS
d_flipS_2880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_flipS_2880 ~v0 ~v1 ~v2 ~v3 = du_flipS_2880
du_flipS_2880 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_flipS_2880 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_flipS_1706 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromBuf
d_fromBuf_2882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_fromBuf_2882 ~v0 ~v1 v2 ~v3 = du_fromBuf_2882 v2
du_fromBuf_2882 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_fromBuf_2882 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromBuf_1026 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromRegsP
d_fromRegsP_2884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_fromRegsP_2884 ~v0 ~v1 v2 ~v3 = du_fromRegsP_2884 v2
du_fromRegsP_2884 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_fromRegsP_2884 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromRegsP_1176 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fromSlot
d_fromSlot_2886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_fromSlot_2886 ~v0 ~v1 v2 ~v3 = du_fromSlot_2886 v2
du_fromSlot_2886 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_fromSlot_2886 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_fromSlot_1002 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fuse?
d_fuse'63'_2888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
d_fuse'63'_2888 ~v0 ~v1 v2 v3 = du_fuse'63'_2888 v2 v3
du_fuse'63'_2888 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Bool
du_fuse'63'_2888 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe du_fuse'63'_1678 (coe v0) (coe v1) v5 v6 v7 v8 v9 v10
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.fuseC
d_fuseC_2890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_fuseC_2890 v0 v1 v2 v3
  = coe
      d_fuseC_1772 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.get
d_get_2892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_get_2892 ~v0 ~v1 v2 ~v3 = du_get_2892 v2
du_get_2892 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
du_get_2892 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_get_970 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.goto
d_goto_2894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_goto_2894 ~v0 ~v1 ~v2 ~v3 = du_goto_2894
du_goto_2894 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_goto_2894 v0 v1 v2 v3 v4 v5 v6 = coe du_goto_1112 v0 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.gp
d_gp_2896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_2896 ~v0 ~v1 ~v2 ~v3 = du_gp_2896
du_gp_2896 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_2896 v0 v1 v2 v3 v4 v5 = coe du_gp_962 v3 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.inReg
d_inReg_2898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_inReg_2898 ~v0 ~v1 v2 ~v3 = du_inReg_2898 v2
du_inReg_2898 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
du_inReg_2898 v0 v1 v2 v3 v4 v5 v6
  = coe du_inReg_958 (coe v0) v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.insC
d_insC_2900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_insC_2900 v0 v1 v2 v3
  = coe
      d_insC_1414 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.into
d_into_2902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_into_2902 ~v0 ~v1 v2 ~v3 = du_into_2902 v2
du_into_2902 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_into_2902 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_into_980 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.jumpTo
d_jumpTo_2904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_jumpTo_2904 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_jumpTo_1118 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v13 -> v2)) v4 v5 v7 v9 v10 v11 v12
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.lab
d_lab_2906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_2906 ~v0 ~v1 ~v2 ~v3 = du_lab_2906
du_lab_2906 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_2906 v0 v1 v2 v3 v4 v5 = coe du_lab_1012 v0 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litC
d_litC_2908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_litC_2908 v0 v1 v2 v3
  = coe
      d_litC_1754 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litInto
d_litInto_2910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_litInto_2910 ~v0 ~v1 v2 ~v3 = du_litInto_2910 v2
du_litInto_2910 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_litInto_2910 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_litInto_986 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litM
d_litM_2912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_litM_2912 v0 v1 v2 v3
  = coe
      d_litM_1768 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litO
d_litO_2914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
d_litO_2914 ~v0 ~v1 ~v2 ~v3 = du_litO_2914
du_litO_2914 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  Maybe Integer
du_litO_2914 v0 v1 v2 v3 v4 v5 = coe du_litO_1286 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.litsM
d_litsM_2916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
d_litsM_2916 ~v0 ~v1 ~v2 ~v3 = du_litsM_2916
du_litsM_2916 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [Integer] -> Integer -> Maybe Integer
du_litsM_2916 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_litsM_1292 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.locN
d_locN_2918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_locN_2918 ~v0 ~v1 v2 ~v3 = du_locN_2918 v2
du_locN_2918 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
du_locN_2918 v0 v1 v2 v3 v4 v5 v6
  = coe du_locN_966 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.locOf
d_locOf_2920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
d_locOf_2920 ~v0 ~v1 v2 ~v3 = du_locOf_2920 v2
du_locOf_2920 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_420
du_locOf_2920 v0 v1 v2 v3 v4 v5 v6
  = coe du_locOf_1036 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.movesChk
d_movesChk_2922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesChk_2922 ~v0 ~v1 v2 ~v3 = du_movesChk_2922 v2
du_movesChk_2922 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_movesChk_2922 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_movesChk_1096 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.movesTo
d_movesTo_2924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_movesTo_2924 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_movesTo_1104 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v12 -> v2)) v5 v7 v9 v10 v11
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.namesToRegs
d_namesToRegs_2926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_namesToRegs_2926 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_namesToRegs_1230 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v10 -> v2)) v5 v7 v9
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.noMem
d_noMem_2928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
d_noMem_2928 ~v0 ~v1 ~v2 ~v3 = du_noMem_2928
du_noMem_2928 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784
du_noMem_2928 v0 v1 v2 v3 v4 v5 = coe du_noMem_1394
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.okO
d_okO_2930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
d_okO_2930 ~v0 ~v1 ~v2 v3 = du_okO_2930 v3
du_okO_2930 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
du_okO_2930 v0 v1 v2 v3 v4 v5 v6 = coe du_okO_1312 (coe v0) v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.once
d_once_2932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_once_2932 ~v0 ~v1 ~v2 ~v3 = du_once_2932
du_once_2932 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
du_once_2932 v0 v1 v2 v3 v4 v5 = coe du_once_1666 v4 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opAt
d_opAt_2934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_opAt_2934 v0 v1 v2 v3
  = coe
      d_opAt_1326 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opKn
d_opKn_2936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_opKn_2936 v0 v1 v2 v3
  = coe
      d_opKn_1328 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opLd
d_opLd_2938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opLd_2938 v0 v1 v2 v3
  = coe
      d_opLd_1330 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.opRegs
d_opRegs_2940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRegs_2940 v0 v1 v2 v3
  = coe
      d_opRegs_1324 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.orC
d_orC_2942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_orC_2942 ~v0 ~v1 ~v2 ~v3 = du_orC_2942
du_orC_2942 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_orC_2942 v0 v1 v2 v3 v4 v5 v6 = coe du_orC_1650 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.orM
d_orM_2944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_2944 ~v0 ~v1 ~v2 ~v3 = du_orM_2944
du_orM_2944 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_2944 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_orM_1698 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.outC
d_outC_2946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_outC_2946 ~v0 ~v1 v2 ~v3 = du_outC_2946 v2
du_outC_2946 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_384 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_outC_2946 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_outC_1144 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pairsA
d_pairsA_2948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsA_2948 ~v0 ~v1 v2 ~v3 = du_pairsA_2948 v2
du_pairsA_2948 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsA_2948 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_pairsA_1056 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pairsL
d_pairsL_2950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsL_2950 ~v0 ~v1 v2 ~v3 = du_pairsL_2950 v2
du_pairsL_2950 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsL_2950 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_pairsL_1040 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.paramsAt
d_paramsAt_2952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_paramsAt_2952 ~v0 ~v1 ~v2 ~v3 = du_paramsAt_2952
du_paramsAt_2952 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_paramsAt_2952 v0 v1 v2 v3 v4 v5 v6 = coe du_paramsAt_2276 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.paramsIn
d_paramsIn_2954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_paramsIn_2954 ~v0 ~v1 v2 ~v3 = du_paramsIn_2954 v2
du_paramsIn_2954 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_paramsIn_2954 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_paramsIn_2350 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.pickL
d_pickL_2956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_2956 ~v0 ~v1 ~v2 ~v3 = du_pickL_2956
du_pickL_2956 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_2956 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_pickL_1742 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.put
d_put_2958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_put_2958 ~v0 ~v1 v2 ~v3 = du_put_2958 v2
du_put_2958 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_put_2958 v0 v1 v2 v3 v4 v5 v6 = coe du_put_976 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regM
d_regM_2960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_regM_2960 v0 v1 v2 v3
  = coe
      d_regM_1770 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regO
d_regO_2962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_regO_2962 v0 v1 v2 v3
  = coe
      d_regO_1688 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regPairs
d_regPairs_2964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_regPairs_2964 ~v0 ~v1 ~v2 ~v3 = du_regPairs_2964
du_regPairs_2964 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_regPairs_2964 v0 v1 v2 v3 v4 v5 v6 = coe du_regPairs_1194 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regsToBuf
d_regsToBuf_2966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_regsToBuf_2966 ~v0 ~v1 ~v2 ~v3 = du_regsToBuf_2966
du_regsToBuf_2966 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_regsToBuf_2966 v0 v1 v2 v3 v4 v5 v6
  = coe du_regsToBuf_1210 v5 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.regsToNames
d_regsToNames_2968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_regsToNames_2968 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_regsToNames_1234 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe (\ v10 -> v2)) v5 v7 v9
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.retOut
d_retOut_2970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_retOut_2970 ~v0 ~v1 v2 ~v3 = du_retOut_2970 v2
du_retOut_2970 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_retOut_2970 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_retOut_1534 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.seqC
d_seqC_2972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_seqC_2972 v0 v1 v2 v3
  = coe
      d_seqC_1756 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.sl
d_sl_2974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_sl_2974 ~v0 ~v1 v2 ~v3 = du_sl_2974 v2
du_sl_2974 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
du_sl_2974 v0 v1 v2 v3 v4 v5 v6 = coe du_sl_954 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.spillFor
d_spillFor_2976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillFor_2976 ~v0 ~v1 ~v2 v3 = du_spillFor_2976 v3
du_spillFor_2976 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillFor_2976 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_spillFor_1264 (coe v0) v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.spillRegs
d_spillRegs_2978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillRegs_2978 ~v0 ~v1 ~v2 ~v3 = du_spillRegs_2978
du_spillRegs_2978 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillRegs_2978 v0 v1 v2 v3 v4 = coe du_spillRegs_1262
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.srcO
d_srcO_2980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678
d_srcO_2980 ~v0 ~v1 ~v2 ~v3 = du_srcO_2980
du_srcO_2980 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3678
du_srcO_2980 v0 v1 v2 v3 v4 v5 = coe du_srcO_1314 v5
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagM
d_tagM_2982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagM_2982 v0 v1 v2 v3
  = coe
      d_tagM_1764 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagR
d_tagR_2984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagR_2984 v0 v1 v2 v3
  = coe
      d_tagR_1766 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.tagS
d_tagS_2986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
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
d_tagS_2986 ~v0 ~v1 v2 ~v3 = du_tagS_2986 v2
du_tagS_2986 ::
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
du_tagS_2986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe du_tagS_1728 (coe v0) v4 v5 v6 v7 v8 v9 v10
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.testC
d_testC_2988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_testC_2988 ~v0 ~v1 v2 ~v3 = du_testC_2988 v2
du_testC_2988 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_testC_2988 v0 v1 v2 v3 v4 v5 v6
  = coe du_testC_1544 (coe v0) v2 v4 v6
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toBuf
d_toBuf_2990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_toBuf_2990 ~v0 ~v1 v2 ~v3 = du_toBuf_2990 v2
du_toBuf_2990 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_toBuf_2990 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toBuf_1016 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toRegsP
d_toRegsP_2992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_toRegsP_2992 ~v0 ~v1 v2 ~v3 = du_toRegsP_2992 v2
du_toRegsP_2992 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_toRegsP_2992 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toRegsP_1166 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.toSlot
d_toSlot_2994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_toSlot_2994 ~v0 ~v1 v2 ~v3 = du_toSlot_2994 v2
du_toSlot_2994 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_toSlot_2994 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_toSlot_996 (coe v0) v2 v4 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.viaQ
d_viaQ_2996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_viaQ_2996 ~v0 ~v1 ~v2 ~v3 = du_viaQ_2996
du_viaQ_2996 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_viaQ_2996 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_viaQ_1222 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.viaS
d_viaS_2998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_viaS_2998 ~v0 ~v1 ~v2 ~v3 = du_viaS_2998
du_viaS_2998 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_viaS_2998 v0 v1 v2 v3 v4 v5 v6 v7 = coe du_viaS_1716 v5 v6 v7
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.vopBuf
d_vopBuf_3000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_vopBuf_3000 ~v0 ~v1 v2 ~v3 = du_vopBuf_3000 v2
du_vopBuf_3000 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_vopBuf_3000 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe du_vopBuf_1248 (coe v0) v2 v4 v6 v7 v8
-- Once.LinCore.VCode.Compile.Emit.Emit.InFun.vopReg
d_vopReg_3002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_vopReg_3002 ~v0 ~v1 v2 ~v3 = du_vopReg_3002 v2
du_vopReg_3002 ::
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
du_vopReg_3002 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe du_vopReg_1396 (coe v0) v2 v4 v6 v7 v8 v9
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.alignOf
d_alignOf_3022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_alignOf_3022 ~v0 ~v1 ~v2 v3 = du_alignOf_3022 v3
du_alignOf_3022 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_alignOf_3022 v0 = coe du_alignOf_2652 (coe v0)
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.bare
d_bare_3024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bare_3024 v0 v1 v2 v3 v4 v5
  = coe
      du_bare_2656 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v6 -> v2))
      v5
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.frOf
d_frOf_3026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frOf_3026 v0 v1 v2 v3
  = coe
      d_frOf_2660 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.funC
d_funC_3028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_funC_3028 v0 v1 v2 v3
  = coe
      d_funC_2664 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.funsC
d_funsC_3030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_funsC_3030 v0 v1 v2 v3
  = coe
      d_funsC_2668 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
-- Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC
d_progC_3032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_progC_3032 v0 v1 v2 v3
  = coe
      d_progC_2674 (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v4 -> v2))
