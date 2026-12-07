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

module MAlonzo.Code.Once.LinCore.VEmit where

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
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.VAlloc
import qualified MAlonzo.Code.Once.LinCore.VCheck
import qualified MAlonzo.Code.Once.LinCore.VCode
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VEmit._.Sig
d_Sig_10 a0 = ()
-- Once.LinCore.VEmit._.Sig.info
d_info_16 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_16 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)
-- Once.LinCore.VEmit._.Sig.sA
d_sA_18 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_18 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v0)
-- Once.LinCore.VEmit._.Sig.sB
d_sB_20 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_20 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v0)
-- Once.LinCore.VEmit._.VBlock
d_VBlock_26 a0 a1 = ()
-- Once.LinCore.VEmit._.VCode
d_VCode_30 a0 a1 = ()
-- Once.LinCore.VEmit._.VFun
d_VFun_32 a0 a1 = ()
-- Once.LinCore.VEmit._.VIns
d_VIns_36 a0 a1 = ()
-- Once.LinCore.VEmit._.VBlock.body
d_body_218 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126
d_body_218 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v0)
-- Once.LinCore.VEmit._.VBlock.params
d_params_220 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 -> [AgdaAny]
d_params_220 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v0)
-- Once.LinCore.VEmit._.VFun.blocks
d_blocks_236 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150]
d_blocks_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0)
-- Once.LinCore.VEmit._.VFun.entry
d_entry_238 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126
d_entry_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)
-- Once.LinCore.VEmit._.VFun.frame
d_frame_240 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
d_frame_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_182 (coe v0)
-- Once.LinCore.VEmit._.VFun.name
d_name_242 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_180 (coe v0)
-- Once.LinCore.VEmit._.VFun.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0)
-- Once.LinCore.VEmit.labOf
d_labOf_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_labOf_286 ~v0 v1 v2 = du_labOf_286 v1 v2
du_labOf_286 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_labOf_286 v0 v1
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
-- Once.LinCore.VEmit.Emit.inlOp
d_inlOp_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inlOp_310 ~v0 ~v1 ~v2 v3 v4 v5 v6 = du_inlOp_310 v3 v4 v5 v6
du_inlOp_310 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inlOp_310 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_564 v0 v1 v2 v3
-- Once.LinCore.VEmit.Emit.Kind
d_Kind_314 a0 a1 a2 a3 = ()
data T_Kind_314 = C_k'45'reg_316 | C_k'45'mem_318 | C_k'45'none_320
-- Once.LinCore.VEmit.Emit.kind
d_kind_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_314
d_kind_324 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_kind_324 v5
du_kind_324 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_314
du_kind_324 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_320
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_320
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_316
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_316
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_318
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_318
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.wordsB
d_wordsB_328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsB_328 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_wordsB_328 v4 v5
du_wordsB_328 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsB_328 v0 v1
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
                       (coe du_wordsB_328 (coe v7) (coe v5))
                       (coe du_wordsB_328 (coe v8) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VEmit.Emit.pureE
d_pureE_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_336 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pureE_336 v5
du_pureE_336 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_336 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VEmit.Emit.regK
d_regK_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Kind_314 -> Bool
d_regK_338 ~v0 ~v1 ~v2 ~v3 v4 = du_regK_338 v4
du_regK_338 :: T_Kind_314 -> Bool
du_regK_338 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         C_k'45'reg_316 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VEmit.Emit.regSig
d_regSig_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
d_regSig_340 ~v0 ~v1 ~v2 v3 v4 = du_regSig_340 v3 v4
du_regSig_340 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
du_regSig_340 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_inlOp_310 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_pureE_336
            (coe
               MAlonzo.Code.Once.SigOp.Info.du_effect_216
               (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_wordsB_328
               (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v1))
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
            (coe
               du_regK_338
               (coe
                  du_kind_324
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1)))))))
-- Once.LinCore.VEmit.Emit.Loc
d_Loc_344 a0 a1 a2 a3 = ()
data T_Loc_344 = C_lr_346 Integer | C_ls_348 Integer
-- Once.LinCore.VEmit.Emit.eqLoc
d_eqLoc_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 -> T_Loc_344 -> Bool
d_eqLoc_350 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_eqLoc_350 v4 v5
du_eqLoc_350 :: T_Loc_344 -> T_Loc_344 -> Bool
du_eqLoc_350 v0 v1
  = case coe v0 of
      C_lr_346 v2
        -> case coe v1 of
             C_lr_346 v3 -> coe eqInt (coe v2) (coe v3)
             C_ls_348 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ls_348 v2
        -> case coe v1 of
             C_lr_346 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_ls_348 v3 -> coe eqInt (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.tmpL
d_tmpL_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 -> T_Loc_344
d_tmpL_368 ~v0 ~v1 ~v2 ~v3 = du_tmpL_368
du_tmpL_368 :: T_Loc_344
du_tmpL_368 = coe C_ls_348 (coe (0 :: Integer))
-- Once.LinCore.VEmit.Emit.pairStep
d_pairStep_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 ->
  T_Loc_344 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairStep_370 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_pairStep_370 v4 v5 v6
du_pairStep_370 ::
  T_Loc_344 ->
  T_Loc_344 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairStep_370 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqLoc_350 (coe v0) (coe v1)) (coe v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
         (coe v2))
-- Once.LinCore.VEmit.Emit.moveL
d_moveL_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_moveL_378 ~v0 ~v1 ~v2 ~v3 v4 = du_moveL_378 v4
du_moveL_378 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_moveL_378 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v1 of
             C_lr_346 v3
               -> case coe v2 of
                    C_lr_346 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_348 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ls_348 v3
               -> case coe v2 of
                    C_lr_346 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v4)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    C_ls_348 v4
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v3)))
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.readBy
d_readBy_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readBy_396 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_readBy_396 v4 v5
du_readBy_396 ::
  T_Loc_344 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_readBy_396 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe du_eqLoc_350 (coe v4) (coe v0))
                    (coe du_readBy_396 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.pick
d_pick_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick_406 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_pick_406 v4 v5 v6
du_pick_406 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick_406 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_readBy_396
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)) (coe v0))
             (coe
                du_pick_406 (coe v0)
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
-- Once.LinCore.VEmit.Emit.redirect
d_redirect_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_redirect_420 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_redirect_420 v4 v5
du_redirect_420 ::
  T_Loc_344 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_redirect_420 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_eqLoc_350 (coe v2) (coe v0)) (coe du_tmpL_368) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.pmGo
d_pmGo_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmGo_428 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v6 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (coe
                d_pmStep_430 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v5)
                (coe
                   du_pick_406 (coe v5)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v5)))
-- Once.LinCore.VEmit.Emit.pmStep
d_pmStep_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmStep_430 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                    (coe
                       d_pmGo_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v5 of
             [] -> coe v5
             (:) v7 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                              (coe du_tmpL_368))
                           (coe
                              d_pmGo_428 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_map_22
                                    (coe du_redirect_420 (coe v10)) (coe v8))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.pmSeq
d_pmSeq_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pmSeq_456 v0 v1 v2 v3 v4
  = coe
      d_pmGo_428 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         addInt
         (coe
            addInt (coe (1 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
      (coe v4)
-- Once.LinCore.VEmit.Emit.movesL
d_movesL_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_movesL_460 ~v0 ~v1 ~v2 ~v3 v4 = du_movesL_460 v4
du_movesL_460 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_movesL_460 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_moveL_378 (coe v1)) (coe du_movesL_460 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.stepB
d_stepB_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 -> T_Loc_344 -> T_Loc_344 -> T_Loc_344
d_stepB_466 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_stepB_466 v4 v5 v6
du_stepB_466 :: T_Loc_344 -> T_Loc_344 -> T_Loc_344 -> T_Loc_344
du_stepB_466 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqLoc_350 (coe v2) (coe v1)) (coe v0) (coe v2)
-- Once.LinCore.VEmit.Emit.backL
d_backL_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_344 -> T_Loc_344
d_backL_474 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_backL_474 v4 v5
du_backL_474 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> T_Loc_344 -> T_Loc_344
du_backL_474 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_stepB_466 (coe v4) (coe v5) (coe du_backL_474 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.tgtOf
d_tgtOf_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  T_Loc_344 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_tgtOf_486 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_tgtOf_486 v4 v5
du_tgtOf_486 ::
  T_Loc_344 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_tgtOf_486 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe du_eqLoc_350 (coe v0) (coe v5))
                    (coe du_tgtOf_486 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.allM
d_allM_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allM_496 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_allM_496 v4 v5
du_allM_496 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_allM_496 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allM_496 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.pmOK
d_pmOK_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_pmOK_506 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_pmOK_506 v4 v5
du_pmOK_506 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_pmOK_506 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_allM_496
         (coe
            (\ v2 ->
               coe
                 du_eqLoc_350
                 (coe
                    du_backL_474 (coe v1)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))))
         (coe v0))
      (coe
         du_allM_496
         (coe
            (\ v2 ->
               MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    du_eqLoc_350
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe du_tmpL_368))
                 (coe
                    du_tgtOf_486
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)) (coe v0))))
         (coe v1))
-- Once.LinCore.VEmit.Emit.maxN
d_maxN_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [Integer] -> Integer
d_maxN_516 ~v0 ~v1 ~v2 ~v3 v4 = du_maxN_516 v4
du_maxN_516 :: [Integer] -> Integer
du_maxN_516 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe du_maxN_516 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.namesI
d_namesI_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_namesI_522 ~v0 ~v1 ~v2 ~v3 v4 = du_namesI_522 v4
du_namesI_522 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_namesI_522 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.C_vfreec_122 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufI
d_bufI_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
d_bufI_596 ~v0 ~v1 ~v2 ~v3 v4 = du_bufI_596 v4
du_bufI_596 :: MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
du_bufI_596 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v2 v3 v4
           -> coe
                addInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v2 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v5)
         _ -> coe v1)
-- Once.LinCore.VEmit.Emit.sizeC
d_sizeC_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_620 ~v0 ~v1 ~v2 ~v3 v4 = du_sizeC_620 v4
du_sizeC_620 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_620 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_maxN_516 (coe du_namesI_522 (coe v1)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_sizeC_620 (coe v2))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_bufI_596 (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_sizeC_620 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_516 (coe v2))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_maxN_516
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_516 (coe v1))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeBs
d_sizeBs_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_644 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sizeBs_644 v4 v5
du_sizeBs_644 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_644 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_sizeBs_644 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_maxN_516
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            du_sizeC_620
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.List.Base.du_length_268
                         (MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_sizeC_620
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeF
d_sizeF_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_656 ~v0 ~v1 ~v2 ~v3 v4 = du_sizeF_656 v4
du_sizeF_656 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_656 v0
  = coe
      du_sizeBs_644
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               du_maxN_516
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_sizeC_620
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_sizeC_620
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0))))))
-- Once.LinCore.VEmit.Emit.usesC
d_usesC_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
d_usesC_662 ~v0 ~v1 ~v2 ~v3 v4 = du_usesC_662 v4
du_usesC_662 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
du_usesC_662 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe MAlonzo.Code.Once.LinCore.VAlloc.du_useI_286 (coe v1))
             (coe du_usesC_662 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.usesF
d_usesF_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> [Integer]
d_usesF_684 ~v0 ~v1 ~v2 ~v3 v4 = du_usesF_684 v4
du_usesF_684 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> [Integer]
du_usesF_684 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.List.Base.du__'43''43'__32
              (coe
                 du_usesC_662
                 (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v1)))))
      (coe
         du_usesC_662
         (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0))
-- Once.LinCore.VEmit.Emit.countN
d_countN_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer -> [Integer] -> Integer
d_countN_692 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_countN_692 v4 v5
du_countN_692 :: Integer -> [Integer] -> Integer
du_countN_692 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_692 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.sl
d_sl_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_sl_714 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 = du_sl_714 v5 v7 v9
du_sl_714 :: Integer -> (Integer -> Integer) -> Integer -> Integer
du_sl_714 v0 v1 v2
  = coe addInt (coe addInt (coe (1 :: Integer)) (coe v1 v2)) (coe v0)
-- Once.LinCore.VEmit.Emit.InFun.inReg
d_inReg_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_inReg_718 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9
  = du_inReg_718 v2 v7 v9
du_inReg_718 :: Integer -> (Integer -> Integer) -> Integer -> Bool
du_inReg_718 v0 v1 v2 = coe ltInt (coe v1 v2) (coe v0)
-- Once.LinCore.VEmit.Emit.InFun.gp
d_gp_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_722 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 = du_gp_722 v7 v9
du_gp_722 ::
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_722 v0 v1
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0 v1)
-- Once.LinCore.VEmit.Emit.InFun.locN
d_locN_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_locN_726 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_locN_726 v2 v5 v7 v9
du_locN_726 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_locN_726 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3)) (coe v2 v3)
      (coe addInt (coe du_sl_714 (coe v1) (coe v2) (coe v3)) (coe v0))
-- Once.LinCore.VEmit.Emit.InFun.get
d_get_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
d_get_730 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_get_730 v2 v5 v7 v9 v10
du_get_730 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
du_get_730 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v4))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
            (coe du_gp_722 (coe v2) (coe v4)))
         (coe v3))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
               (coe du_sl_714 (coe v1) (coe v2) (coe v4))))
         (coe v3))
-- Once.LinCore.VEmit.Emit.InFun.put
d_put_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_put_736 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_put_736 v2 v5 v7 v9
du_put_736 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_put_736 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe du_gp_722 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
               (coe du_sl_714 (coe v1) (coe v2) (coe v3))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VEmit.Emit.InFun.into
d_into_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2974 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_into_740 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_into_740 v2 v5 v7 v9 v10
du_into_740 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2974 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_into_740 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996 (coe v4)
            (coe du_gp_722 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996 (coe v4)
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                  (coe du_sl_714 (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.toSlot
d_toSlot_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_toSlot_746 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_toSlot_746 v2 v5 v7 v9 v10
du_toSlot_746 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_toSlot_746 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
            (coe du_gp_722 (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v4)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                  (coe du_sl_714 (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v4)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.fromSlot
d_fromSlot_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_fromSlot_752 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_fromSlot_752 v2 v5 v7 v9 v10
du_fromSlot_752 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_fromSlot_752 v0 v1 v2 v3 v4
  = coe
      du_into_740 (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v3)))
-- Once.LinCore.VEmit.Emit.InFun.base
d_base_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_758 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_base_758 v2 v5 v7 v9
du_base_758 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_758 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe du_gp_722 (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                     (coe du_sl_714 (coe v1) (coe v2) (coe v3))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
-- Once.LinCore.VEmit.Emit.InFun.lab
d_lab_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_762 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 v9 = du_lab_762 v4 v9
du_lab_762 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_762 v0 v1 = coe du_labOf_286 (coe v0) (coe v1)
-- Once.LinCore.VEmit.Emit.InFun.toBuf
d_toBuf_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_toBuf_766 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_toBuf_766 v2 v5 v7 v9 v10
du_toBuf_766 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_toBuf_766 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toSlot_746 (coe v0) (coe v1) (coe v2) (coe v5) (coe v3))
             (coe
                du_toBuf_766 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.fromBuf
d_fromBuf_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_fromBuf_776 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_fromBuf_776 v2 v5 v7 v9 v10
du_fromBuf_776 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_fromBuf_776 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_fromSlot_752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe
                du_fromBuf_776 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.locOf
d_locOf_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) -> [Integer] -> Integer -> T_Loc_344
d_locOf_786 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_locOf_786 v2 v5 v7 v9
du_locOf_786 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> T_Loc_344
du_locOf_786 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe C_lr_346 (coe v2 v3))
      (coe C_ls_348 (coe du_sl_714 (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VEmit.Emit.InFun.pairsL
d_pairsL_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairsL_790 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_pairsL_790 v2 v5 v7 v9 v10
du_pairsL_790 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairsL_790 v0 v1 v2 v3 v4
  = case coe v3 of
      [] -> coe v3
      (:) v5 v6
        -> case coe v4 of
             [] -> coe v4
             (:) v7 v8
               -> coe
                    du_pairStep_370
                    (coe du_locOf_786 (coe v0) (coe v1) (coe v2) (coe v5))
                    (coe du_locOf_786 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe du_pairsL_790 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.differ
d_differ_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_806 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_differ_806 v2 v5 v7 v9 v10
du_differ_806 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_806 v0 v1 v2 v3 v4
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
                       eqInt (coe du_locN_726 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locN_726 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_differ_806 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_differ_806 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe du_differ_806 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.bufMoves
d_bufMoves_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_bufMoves_824 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_bufMoves_824 v2 v5 v7 v9 v10
du_bufMoves_824 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_bufMoves_824 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_766 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_differ_806 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
      (coe
         du_fromBuf_776 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_differ_806 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VEmit.Emit.InFun.movesChk
d_movesChk_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_movesChk_830 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12
  = du_movesChk_830 v2 v5 v7 v9 v10 v11 v12
du_movesChk_830 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_movesChk_830 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_pmOK_506 (coe v5) (coe v6)) (coe du_movesL_460 (coe v6))
      (coe du_bufMoves_824 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VEmit.Emit.InFun.movesTo
d_movesTo_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_movesTo_840 v0 v1 v2 v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_movesTo_840 v0 v1 v2 v3 v5 v7 v9 v10 v11
du_movesTo_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_movesTo_840 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_movesChk_830 (coe v2) (coe v4) (coe v5) (coe v8) (coe v6 v7)
      (coe du_pairsL_790 (coe v2) (coe v4) (coe v5) (coe v8) (coe v6 v7))
      (coe
         d_pmSeq_456 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe
            du_pairsL_790 (coe v2) (coe v4) (coe v5) (coe v8) (coe v6 v7)))
-- Once.LinCore.VEmit.Emit.InFun.goto
d_goto_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_goto_848 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_goto_848 v4 v9 v10
du_goto_848 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_goto_848 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v2) (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2916
               (coe du_lab_762 (coe v0) (coe v2))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VEmit.Emit.InFun.jumpTo
d_jumpTo_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_jumpTo_854 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12
  = du_jumpTo_854 v0 v1 v2 v3 v4 v5 v7 v9 v10 v11 v12
du_jumpTo_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_jumpTo_854 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_movesTo_840 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
         (coe v6) (coe v7) (coe v9) (coe v10))
      (coe du_goto_848 (coe v4) (coe v8) (coe v9))
-- Once.LinCore.VEmit.Emit.InFun.argC
d_argC_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_314 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_argC_864 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_argC_864 v2 v5 v7 v9 v10
du_argC_864 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_314 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_argC_864 v0 v1 v2 v3 v4
  = case coe v3 of
      C_k'45'reg_316
        -> case coe v4 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                          (coe (0 :: Integer)))
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                       (coe v4))
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       du_get_730 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_318
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_k'45'none_320
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.ansC
d_ansC_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_314 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_ansC_872 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_ansC_872 v9 v10
du_ansC_872 ::
  T_Kind_314 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_ansC_872 v0 v1
  = case coe v0 of
      C_k'45'reg_316 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_318
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_320 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.outC
d_outC_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  T_Kind_314 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_outC_880 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_outC_880 v2 v5 v7 v9 v10 v11
du_outC_880 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_314 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_outC_880 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_k'45'reg_316
        -> case coe v5 of
             [] -> coe v5
             (:) v6 v7 -> coe du_put_736 (coe v0) (coe v1) (coe v2) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_318
        -> coe du_fromBuf_776 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      C_k'45'none_320 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.callArea
d_callArea_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_callArea_896 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_callArea_896 v2 v5 v7 v9
du_callArea_896 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_callArea_896 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_766 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
               (coe (0 :: Integer)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.vopBuf
d_vopBuf_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_vopBuf_900 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11
  = du_vopBuf_900 v2 v5 v7 v9 v10 v11
du_vopBuf_900 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_vopBuf_900 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_766 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_argC_864 (coe v0) (coe v1) (coe v2)
            (coe
               du_kind_324
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
            (coe v4))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_ansC_872
               (coe
                  du_kind_324
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_conB_122
                     (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3006
                  (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3)))
               (coe
                  du_outC_880 (coe v0) (coe v1) (coe v2)
                  (coe
                     du_kind_324
                     (coe
                        MAlonzo.Code.Once.SigOp.Info.d_conB_122
                        (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
                  (coe MAlonzo.Code.Data.List.Base.du_length_268 v4) (coe v5)))))
-- Once.LinCore.VEmit.Emit.InFun.spillRegs
d_spillRegs_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
d_spillRegs_914 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_spillRegs_914
du_spillRegs_914 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54]
du_spillRegs_914
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VEmit.Emit.InFun.consR
d_consR_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_534 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_916 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_consR_916 v9 v10 v11
du_consR_916 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_534 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_916 v0 v1 v2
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
-- Once.LinCore.VEmit.Emit.InFun.Mem′
d_Mem'8242'_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> [Integer] -> ()
d_Mem'8242'_930 = erased
-- Once.LinCore.VEmit.Emit.InFun.opRegs
d_opRegs_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRegs_932 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v11) (coe v11))
      (:) v12 v13
        -> coe
             d_opAt_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v9 v12) (coe v12)
             (coe v10) (coe v13)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.opAt
d_opAt_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opAt_934 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> case coe v14 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
               -> coe
                    d_opMem_936 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v6) (coe v7) (coe v8) (coe v9)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_566 (coe v3))
                    (coe v15) (coe v16) (coe v12) (coe v13)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_inReg_718 (coe v2) (coe v7) (coe v11))
             (coe
                du_consR_916
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_536
                   (coe du_gp_722 (coe v7) (coe v11)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   d_opRegs_932 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v12) (coe v13)))
             (coe
                d_opLd_938 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                      (coe du_sl_714 (coe v5) (coe v7) (coe v11))))
                (coe v12) (coe v13))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.opMem
d_opMem_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opMem_936 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = if coe v10
      then coe
             du_consR_916
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_538 (coe v11)
                (coe v12))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                d_opRegs_932 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v13) (coe v14))
      else coe
             d_opLd_938 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970 (coe v11)
                   (coe v12)))
             (coe v13) (coe v14)
-- Once.LinCore.VEmit.Emit.InFun.opLd
d_opLd_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2974 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opLd_938 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v11 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v13 v14
        -> coe
             du_consR_916
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_536 (coe v13))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996 (coe v10)
                   (coe v13))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                d_opRegs_932 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v14) (coe v12))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.noMem
d_noMem_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_noMem_1008 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_noMem_1008
du_noMem_1008 :: Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_noMem_1008 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VEmit.Emit.InFun.vopReg
d_vopReg_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_vopReg_1010 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12
  = du_vopReg_1010 v2 v5 v7 v9 v10 v11 v12
du_vopReg_1010 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_vopReg_1010 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              du_vopBuf_900 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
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
                                        (coe du_inReg_718 (coe v0) (coe v2) (coe v8))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3012
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_548
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_sA_688
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_sB_690
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_info_692
                                                    (coe v3))
                                                 (coe v12) (coe du_gp_722 (coe v2) (coe v8))))
                                           (coe v9))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3012
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_548
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_sA_688
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_sB_690
                                                    (coe v3))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.d_info_692
                                                    (coe v3))
                                                 (coe v12)
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                                 (coe
                                                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                                                    (coe du_sl_714 (coe v1) (coe v2) (coe v8))))
                                              (coe v9))))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VEmit.Emit.InFun.insC
d_insC_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_insC_1028 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_locN_726 (coe v2) (coe v5) (coe v7) (coe v11))
                (coe du_locN_726 (coe v2) (coe v5) (coe v7) (coe v10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_718 (coe v2) (coe v7) (coe v11))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_inReg_718 (coe v2) (coe v7) (coe v10))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                            (coe du_gp_722 (coe v7) (coe v11)))
                         (coe du_gp_722 (coe v7) (coe v10)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                         (coe du_gp_722 (coe v7) (coe v11))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                            (coe du_sl_714 (coe v5) (coe v7) (coe v10))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   du_into_740 (coe v2) (coe v5) (coe v7) (coe v10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                         (coe du_sl_714 (coe v5) (coe v7) (coe v11))))))
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v11)))
             (coe
                du_into_740 (coe v2) (coe v5) (coe v7) (coe v10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v11)))
                      (coe v12))))
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v10)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_718 (coe v2) (coe v7) (coe v12))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                      (coe du_gp_722 (coe v7) (coe v12))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v10)))
                         (coe v11)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                            (coe du_sl_714 (coe v5) (coe v7) (coe v12))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v10)))
                            (coe v11)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v11)))
             (coe
                du_into_740 (coe v2) (coe v5) (coe v7) (coe v10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2982
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe du_base_758 (coe v2) (coe v5) (coe v7) (coe v11)))
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3010
                (coe v11))
             (coe du_put_736 (coe v2) (coe v5) (coe v7) (coe v10))
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_730 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3016
                   (coe v11))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v10 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1 v10 v12)
             (coe du_put_736 (coe v2) (coe v5) (coe v7) (coe v11))
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v10 v11
        -> coe
             du_into_740 (coe v2) (coe v5) (coe v7) (coe v10)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2984 (coe v11))
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v10 v11
        -> coe
             du_into_740 (coe v2) (coe v5) (coe v7) (coe v10)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2992 (coe v11))
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_regSig_340 (coe v3) (coe v10))
             (coe
                du_vopReg_1010 (coe v2) (coe v5) (coe v7) (coe v10) (coe v11)
                (coe v12)
                (coe
                   d_opRegs_932 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (\ v13 -> coe du_noMem_1008)
                   (coe du_spillRegs_914) (coe v11)))
             (coe
                du_vopBuf_900 (coe v2) (coe v5) (coe v7) (coe v10) (coe v11)
                (coe v12))
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_730 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3012
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_542))
                (coe du_put_736 (coe v2) (coe v5) (coe v7) (coe v10)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v10 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_callArea_896 (coe v2) (coe v5) (coe v7) (coe v11))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2926
                      (coe v10)))
                (coe
                   du_fromBuf_776 (coe v2) (coe v5) (coe v7) (coe (0 :: Integer))
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v10 v11 v12 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_730 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2982
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v11 (1 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3008)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe du_callArea_896 (coe v2) (coe v5) (coe v7) (coe v12))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3000)
                            (coe
                               du_fromBuf_776 (coe v2) (coe v5) (coe v7) (coe (0 :: Integer))
                               (coe v13)))))))
      MAlonzo.Code.Once.LinCore.VCode.C_vfreec_122 v10 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_730 (coe v2) (coe v5) (coe v7)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v10))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   du_get_730 (coe v2) (coe v5) (coe v7)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v11))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3020
                      (coe v12))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.retOut
d_retOut_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_retOut_1108 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_retOut_1108 v2 v5 v7 v9 v10
du_retOut_1108 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_retOut_1108 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_718 (coe v0) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                      (coe du_gp_722 (coe v2) (coe v5))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                            (coe du_sl_714 (coe v1) (coe v2) (coe v5))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                du_retOut_1108 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.testC
d_testC_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_testC_1118 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9
  = du_testC_1118 v2 v5 v7 v9
du_testC_1118 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_testC_1118 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_718 (coe v0) (coe v2) (coe v3))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                  (coe du_sl_714 (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VEmit.Emit.InFun.br
d_br_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
d_br_1122 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10 v11
  = du_br_1122 v2 v7 v9 v10 v11
du_br_1122 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
du_br_1122 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_2920
         (coe
            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
            (coe du_inReg_718 (coe v0) (coe v1) (coe v2))
            (coe du_gp_722 (coe v1) (coe v2))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe v3) (coe v4))
-- Once.LinCore.VEmit.Emit.InFun.brtC
d_brtC_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_brtC_1130 ~v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 ~v8 v9 v10 v11 v12 v13 v14
            v15
  = du_brtC_1130 v2 v4 v5 v7 v9 v10 v11 v12 v13 v14 v15
du_brtC_1130 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_brtC_1130 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      []
        -> case coe v10 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_testC_1118 (coe v0) (coe v2) (coe v3) (coe v6))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v7) (coe v4))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                du_br_1122 (coe v0) (coe v3) (coe v6)
                                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                (coe du_lab_762 (coe v1) (coe v8)))
                             (coe v10))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                du_br_1122 (coe v0) (coe v3) (coe v6)
                                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                (coe du_lab_762 (coe v1) (coe v7)))
                             (coe du_goto_848 (coe v1) (coe v4) (coe v8)))))
                    (coe v5)
             (:) v11 v12
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_testC_1118 (coe v0) (coe v2) (coe v3) (coe v6))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             du_br_1122 (coe v0) (coe v3) (coe v6)
                             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                             (coe du_lab_762 (coe v1) (coe v7)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                (coe du_goto_848 (coe v1) (coe v4) (coe v8))))))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v11 v12
        -> case coe v10 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_testC_1118 (coe v0) (coe v2) (coe v3) (coe v6))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             du_br_1122 (coe v0) (coe v3) (coe v6)
                             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                             (coe du_lab_762 (coe v1) (coe v8)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                (coe du_goto_848 (coe v1) (coe v4) (coe v7))))))
                    (coe v5)
             (:) v13 v14
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_testC_1118 (coe v0) (coe v2) (coe v3) (coe v6))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             du_br_1122 (coe v0) (coe v3) (coe v6)
                             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                             (coe du_lab_762 (coe v1) (coe v5)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v13)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v14)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2916
                                         (coe du_lab_762 (coe v1) (coe v8))))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                      (coe
                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                                         (coe
                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2914
                                            (coe du_lab_762 (coe v1) (coe v5))))
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
                                            (coe du_goto_848 (coe v1) (coe v4) (coe v7))))))))))
                    (coe addInt (coe (1 :: Integer)) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.consT
d_consT_1188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consT_1188 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_consT_1188 v9 v10
du_consT_1188 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consT_1188 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.once
d_once_1196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> (Integer -> Integer) -> [Integer] -> Integer -> Bool
d_once_1196 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_once_1196 v8 v9
du_once_1196 :: [Integer] -> Integer -> Bool
du_once_1196 v0 v1
  = coe
      eqInt (coe du_countN_692 (coe v1) (coe v0)) (coe (1 :: Integer))
-- Once.LinCore.VEmit.Emit.InFun.atH
d_atH_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_atH_1200 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_atH_1200 v9 v10 v11
du_atH_1200 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_atH_1200 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VEmit.Emit.InFun.fuse?
d_fuse'63'_1208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> [Integer] -> Bool
d_fuse'63'_1208 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_fuse'63'_1208 v2 v3 v7 v8 v9 v10 v11 v12
du_fuse'63'_1208 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> [Integer] -> Bool
du_fuse'63'_1208 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_regSig_340 (coe v1) (coe v6))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_inReg_718 (coe v0) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_once_1196 (coe v3) (coe v4))
            (coe MAlonzo.Code.Once.LinCore.VAlloc.du_memN_262 v4 v7)))
-- Once.LinCore.VEmit.Emit.InFun.codeC
d_codeC_1218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_1218 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v13 v14
        -> coe
             d_seqC_1220 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)
             (coe v14)
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_jumpTo_854 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v7) (coe v9) (coe v10) (coe v13) (coe v14))
             (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v13 v14 v15 v16 v17
        -> coe
             du_brtC_1130 (coe v2) (coe v4) (coe v5) (coe v7) (coe v10)
             (coe v11) (coe v13) (coe v14) (coe v16)
             (coe
                du_movesTo_840 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v9) (coe v14) (coe v15))
             (coe
                du_movesTo_840 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                (coe v7) (coe v9) (coe v16) (coe v17))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v5)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_retOut_1108 (coe v2) (coe v5) (coe v7) (coe (0 :: Integer))
                      (coe v13))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2924 (coe v6)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2930))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v11)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.seqC
d_seqC_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seqC_1220 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = let v14
          = coe
              du_consT_1188
              (coe
                 d_insC_1028 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v12))
              (coe
                 d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe v13)) in
    coe
      (case coe v12 of
         MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v15 v16 v17
           -> case coe v13 of
                MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v18 v19
                  -> case coe v18 of
                       MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v20 v21 v22
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 du_fuse'63'_1208 (coe v2) (coe v3) (coe v7) (coe v8) (coe v15)
                                 (coe v16) (coe v20) (coe v21))
                              (coe
                                 d_fuseC_1222 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v20) (coe v21) (coe v22) (coe v19) (coe v13)
                                 (coe
                                    d_opRegs_932 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8)
                                    (coe
                                       du_atH_1200 (coe v15)
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                          (coe du_gp_722 (coe v7) (coe v16)) (coe v17)))
                                    (coe du_spillRegs_914) (coe v21)))
                              (coe
                                 du_consT_1188
                                 (coe
                                    d_insC_1028 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v12))
                                 (coe
                                    d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v13)))
                       _ -> coe v14
                _ -> coe v14
         _ -> coe v14)
-- Once.LinCore.VEmit.Emit.InFun.fuseC
d_fuseC_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fuseC_1222 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18
  = let v19
          = coe
              du_consT_1188
              (coe
                 d_insC_1028 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v6) (coe v7) (coe v8) (coe v12))
              (coe
                 d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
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
                              du_consT_1188
                              (coe
                                 du_vopReg_1010 (coe v2) (coe v5) (coe v7) (coe v13) (coe v14)
                                 (coe v15) (coe v18))
                              (coe
                                 d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v16))
                       _ -> coe v19
                _ -> coe v19
         _ -> coe v19)
-- Once.LinCore.VEmit.Emit.InFun.paramsAt
d_paramsAt_1344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [Integer]
d_paramsAt_1344 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_paramsAt_1344 v9 v10
du_paramsAt_1344 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [Integer]
du_paramsAt_1344 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_1344 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.blocksC
d_blocksC_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_blocksC_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      [] -> coe v12
      (:) v13 v14
        -> coe
             du_blockStep_1380 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v14)
             (coe
                d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe addInt (coe (1 :: Integer)) (coe v10)) (coe v11)
                (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v13)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun._.blockStep
d_blockStep_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_blockStep_1380 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
                 v14 v15 v16 v17
  = du_blockStep_1380 v0 v1 v2 v3 v4 v5 v6 v7 v8 v14 v15 v16 v17
du_blockStep_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_blockStep_1380 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2914
                   (coe du_lab_762 (coe v4) (coe v10))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v13)
                (coe
                   d_blocksC_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                   (coe addInt (coe (1 :: Integer)) (coe v10)) (coe v14) (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.bodyC
d_bodyC_1392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_bodyC_1392 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_bodyB_1410 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v9))
      (coe
         du_paramsAt_1344
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v9)))
      (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v9))
-- Once.LinCore.VEmit.Emit.InFun._.bodyE
d_bodyE_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_bodyE_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12
  = du_bodyE_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12
du_bodyE_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  (Integer -> [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_bodyE_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v12)
             (coe
                d_blocksC_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe (0 :: Integer))
                (coe v13) (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun._.bodyB
d_bodyB_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_bodyB_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12
  = du_bodyB_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12
du_bodyB_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_bodyB_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_bodyE_1400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v10) (coe v9)
      (coe
         d_codeC_1218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v10) (coe (0 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v9) (coe v11))
-- Once.LinCore.VEmit.Emit.InFun.paramsIn
d_paramsIn_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_paramsIn_1418 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 ~v8 v9 v10
  = du_paramsIn_1418 v2 v5 v7 v9 v10
du_paramsIn_1418 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_paramsIn_1418 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_into_740 (coe v0) (coe v1) (coe v2) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3))))
             (coe
                du_paramsIn_1418 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufOf
d_bufOf_1428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
d_bufOf_1428 ~v0 ~v1 ~v2 ~v3 v4 = du_bufOf_1428 v4
du_bufOf_1428 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
du_bufOf_1428 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_656 (coe v0)))
-- Once.LinCore.VEmit.Emit.frOf
d_frOf_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
d_frOf_1430 v0 ~v1 v2 ~v3 v4 = du_frOf_1430 v0 v2 v4
du_frOf_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
du_frOf_1430 v0 v1 v2
  = coe
      addInt
      (coe addInt (coe (1 :: Integer)) (coe du_bufOf_1428 (coe v2)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCheck.d_allocV_264 (coe v0) (coe v1)
               (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (1 :: Integer) v1))
-- Once.LinCore.VEmit.Emit.colA
d_colA_1436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_colA_1436 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_colA_1436 v4 v5
du_colA_1436 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
du_colA_1436 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v0 v1)
      (coe (0 :: Integer))
-- Once.LinCore.VEmit.Emit.colOf
d_colOf_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer -> Integer
d_colOf_1442 v0 ~v1 v2 ~v3 v4 = du_colOf_1442 v0 v2 v4
du_colOf_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer -> Integer
du_colOf_1442 v0 v1 v2
  = coe
      du_colA_1436
      (coe
         MAlonzo.Code.Once.LinCore.VCheck.d_allocV_264 (coe v0) (coe v1)
         (coe v2))
-- Once.LinCore.VEmit.Emit.funC
d_funC_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_funC_1446 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2922
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_180 (coe v4))
            (coe du_frOf_1430 (coe v0) (coe v2) (coe v4))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                  (coe du_bufOf_1428 (coe v4))))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_paramsIn_1418 (coe v2) (coe du_bufOf_1428 (coe v4))
                  (coe du_colOf_1442 (coe v0) (coe v2) (coe v4)) (coe (0 :: Integer))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v4)))
               (coe
                  d_bodyC_1392 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_name_180 (coe v4))
                  (coe du_bufOf_1428 (coe v4))
                  (coe du_frOf_1430 (coe v0) (coe v2) (coe v4))
                  (coe du_colOf_1442 (coe v0) (coe v2) (coe v4))
                  (coe du_usesF_684 (coe v4)) (coe v4)))))
-- Once.LinCore.VEmit.Emit.funsC
d_funsC_1450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_166] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_funsC_1450 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_funC_1446 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe d_funsC_1450 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.progC
d_progC_1456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_166] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_progC_1456 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928
            (coe du_frOf_1430 (coe v0) (coe v2) (coe v4))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_2952)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            d_bodyC_1392 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_180 (coe v4))
            (coe du_bufOf_1428 (coe v4))
            (coe du_frOf_1430 (coe v0) (coe v2) (coe v4))
            (coe du_colOf_1442 (coe v0) (coe v2) (coe v4))
            (coe du_usesF_684 (coe v4)) (coe v4))
         (coe d_funsC_1450 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)))
