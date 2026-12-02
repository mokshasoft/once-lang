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
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.VCode
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VEmit._.VBlock
d_VBlock_26 a0 a1 = ()
-- Once.LinCore.VEmit._.VCode
d_VCode_30 a0 a1 = ()
-- Once.LinCore.VEmit._.VFun
d_VFun_32 a0 a1 = ()
-- Once.LinCore.VEmit._.VIns
d_VIns_36 a0 a1 = ()
-- Once.LinCore.VEmit._.VBlock.body
d_body_216 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_body_216 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v0)
-- Once.LinCore.VEmit._.VBlock.params
d_params_218 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 -> [AgdaAny]
d_params_218 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v0)
-- Once.LinCore.VEmit._.VFun.blocks
d_blocks_234 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_blocks_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VEmit._.VFun.entry
d_entry_236 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_entry_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)
-- Once.LinCore.VEmit._.VFun.frame
d_frame_238 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frame_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_174 (coe v0)
-- Once.LinCore.VEmit._.VFun.name
d_name_240 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v0)
-- Once.LinCore.VEmit._.VFun.params
d_params_242 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> [AgdaAny]
d_params_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)
-- Once.LinCore.VEmit.Emit.Kind
d_Kind_278 a0 a1 = ()
data T_Kind_278 = C_k'45'reg_280 | C_k'45'mem_282 | C_k'45'none_284
-- Once.LinCore.VEmit.Emit.kind
d_kind_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_278
d_kind_288 ~v0 ~v1 ~v2 v3 = du_kind_288 v3
du_kind_288 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_278
du_kind_288 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_284
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_284
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_280
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_280
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_282
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_282
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.maxN
d_maxN_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  [Integer] -> Integer
d_maxN_290 ~v0 ~v1 v2 = du_maxN_290 v2
du_maxN_290 :: [Integer] -> Integer
du_maxN_290 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe du_maxN_290 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.namesI
d_namesI_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_namesI_296 ~v0 ~v1 v2 = du_namesI_296 v2
du_namesI_296 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_namesI_296 v0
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
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufI
d_bufI_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
d_bufI_364 ~v0 ~v1 v2 = du_bufI_364 v2
du_bufI_364 :: MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
du_bufI_364 v0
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
d_sizeC_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_388 ~v0 ~v1 v2 = du_sizeC_388 v2
du_sizeC_388 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_388 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_maxN_290 (coe du_namesI_296 (coe v1)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_sizeC_388 (coe v2))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_bufI_364 (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_sizeC_388 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_290 (coe v2))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_maxN_290
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_290 (coe v1))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeF
d_sizeF_412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_412 ~v0 ~v1 v2 = du_sizeF_412 v2
du_sizeF_412 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_412 v0
  = coe
      du_go_420
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               du_maxN_290
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_sizeC_388
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_sizeC_388
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0))))))
-- Once.LinCore.VEmit.Emit._.go
d_go_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_420 ~v0 ~v1 ~v2 v3 v4 = du_go_420 v3 v4
du_go_420 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_420 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_go_420 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_maxN_290
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            du_sizeC_388
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.List.Base.du_length_268
                         (MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_sizeC_388
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.sl
d_sl_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer -> Integer -> Integer -> Integer
d_sl_442 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_sl_442 v3 v5
du_sl_442 :: Integer -> Integer -> Integer
du_sl_442 v0 v1
  = coe addInt (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v1)
-- Once.LinCore.VEmit.Emit.InFun.lab
d_lab_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_446 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_lab_446 v2 v5
du_lab_446 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_446 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.VEmit.Emit.InFun.toBuf
d_toBuf_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_toBuf_450 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_toBuf_450 v3 v5 v6
du_toBuf_450 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_toBuf_450 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                (coe du_sl_442 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe v1))
                (coe
                   du_toBuf_450 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.fromBuf
d_fromBuf_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_fromBuf_460 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_fromBuf_460 v3 v5 v6
du_fromBuf_460 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_fromBuf_460 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v0) (coe v3)))
                (coe
                   du_fromBuf_460 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.jumpTo
d_jumpTo_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_jumpTo_470 ~v0 ~v1 v2 v3 ~v4 v5 v6 v7
  = du_jumpTo_470 v2 v3 v5 v6 v7
du_jumpTo_470 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_jumpTo_470 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_toBuf_450 (coe v1) (coe (0 :: Integer)) (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_fromBuf_460 (coe v1) (coe (0 :: Integer)) (coe v2 v3))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2382
                  (coe du_lab_446 (coe v0) (coe v3))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.argC
d_argC_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  T_Kind_278 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_argC_478 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_argC_478 v3 v5 v6
du_argC_478 ::
  Integer ->
  T_Kind_278 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_argC_478 v0 v1 v2
  = case coe v1 of
      C_k'45'reg_280
        -> case coe v2 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448
                       (coe (0 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
                       (coe v2))
             (:) v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                       (coe du_sl_442 (coe v0) (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_282
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448
                (coe (0 :: Integer)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_k'45'none_284
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448
                (coe (0 :: Integer)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.ansC
d_ansC_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  T_Kind_278 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_ansC_486 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_ansC_486 v5 v6
du_ansC_486 ::
  T_Kind_278 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_ansC_486 v0 v1
  = case coe v0 of
      C_k'45'reg_280 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_282
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_284 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.outC
d_outC_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  T_Kind_278 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_outC_494 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_outC_494 v3 v5 v6 v7
du_outC_494 ::
  Integer ->
  T_Kind_278 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_outC_494 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_280
        -> case coe v3 of
             [] -> coe v3
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                       (coe du_sl_442 (coe v0) (coe v4)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_282 -> coe du_fromBuf_460 (coe v0) (coe v2) (coe v3)
      C_k'45'none_284 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.callArea
d_callArea_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_callArea_510 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_callArea_510 v3 v5
du_callArea_510 ::
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_callArea_510 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_toBuf_450 (coe v0) (coe (0 :: Integer)) (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.insC
d_insC_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_insC_514 ~v0 v1 ~v2 v3 ~v4 v5 = du_insC_514 v1 v3 v5
du_insC_514 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_insC_514 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                (coe du_sl_442 (coe v1) (coe v4)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v1) (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                (coe du_sl_442 (coe v1) (coe v4)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'at_2500 (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                      (coe du_sl_442 (coe v1) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                (coe du_sl_442 (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                   (coe du_sl_442 (coe v1) (coe v5)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at_2502 (coe v4))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                (coe du_sl_442 (coe v1) (coe v4)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_addr'45'at_2504 (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                      (coe du_sl_442 (coe v1) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2490
                (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v1) (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                (coe du_sl_442 (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2496
                   (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v3 v5)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v1) (coe v4)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load'45'tag'45'lit_2488
                (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v1) (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load'45'code'45'addr_2484
                (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v1) (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toBuf_450 (coe v1) (coe (0 :: Integer)) (coe v4))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_argC_478 (coe v1)
                   (coe
                      du_kind_288
                      (coe
                         MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
                   (coe v4))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_ansC_486
                      (coe
                         du_kind_288
                         (coe
                            MAlonzo.Code.Once.SigOp.Info.d_conB_122
                            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2476
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v3))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v3))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3)))
                      (coe
                         du_outC_494 (coe v1)
                         (coe
                            du_kind_288
                            (coe
                               MAlonzo.Code.Once.SigOp.Info.d_conB_122
                               (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v3))))
                         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4) (coe v5)))))
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                (coe du_sl_442 (coe v1) (coe v4)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2492)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                      (coe du_sl_442 (coe v1) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_callArea_510 (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2390
                      (coe v3)))
                (coe du_fromBuf_460 (coe v1) (coe (0 :: Integer)) (coe v5)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                (coe du_sl_442 (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_addr'45'at_2504
                   (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v4 (1 :: Integer)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2486)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe du_callArea_510 (coe v1) (coe v5))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2462)
                            (coe du_fromBuf_460 (coe v1) (coe (0 :: Integer)) (coe v6)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.codeC
d_codeC_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_588 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_codeC_588 v1 v2 v3 v4 v5 v6 v7
du_codeC_588 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_codeC_588 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_insC_514 (coe v0) (coe v2) (coe v7))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_588 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v8))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   du_codeC_588 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jumpTo_470 (coe v1) (coe v2) (coe v4) (coe v7) (coe v8))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_lea'45'slot_2448
                   (coe du_sl_442 (coe v2) (coe v7)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'input_2434)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2384
                            (coe du_lab_446 (coe v1) (coe v5))))
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe du_jumpTo_470 (coe v1) (coe v2) (coe v4) (coe v10) (coe v11))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2380
                                  (coe du_lab_446 (coe v1) (coe v5))))
                            (coe
                               du_jumpTo_470 (coe v1) (coe v2) (coe v4) (coe v8) (coe v9)))))))
             (coe addInt (coe (1 :: Integer)) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_restore'45'input_2450
                   (coe v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe du_retOut_632 (coe v2) (coe (0 :: Integer)) (coe v7))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2388 (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2394))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun._.retOut
d_retOut_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_retOut_632 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_retOut_632 v3 v8 v9
du_retOut_632 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_retOut_632 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'from'45'slot_2440
                (coe du_sl_442 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at_2502 (coe v1))
                (coe
                   du_retOut_632 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsAt
d_paramsAt_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
d_paramsAt_646 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_paramsAt_646 v5 v6
du_paramsAt_646 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
du_paramsAt_646 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_646 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.bodyC
d_bodyC_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_bodyC_660 ~v0 v1 v2 v3 v4 v5 = du_bodyC_660 v1 v2 v3 v4 v5
du_bodyC_660 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_bodyC_660 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe du_e_672 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
      (coe
         du_go_674 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_e_672 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
         (coe du_bs_668 (coe v4)))
-- Once.LinCore.VEmit.Emit.InFun._.bs
d_bs_668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_bs_668 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_bs_668 v5
du_bs_668 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
du_bs_668 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VEmit.Emit.InFun._.ps
d_ps_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
d_ps_670 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_ps_670 v5
du_ps_670 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
du_ps_670 v0 = coe du_paramsAt_646 (coe du_bs_668 (coe v0))
-- Once.LinCore.VEmit.Emit.InFun._.e
d_e_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_e_672 ~v0 v1 v2 v3 v4 v5 = du_e_672 v1 v2 v3 v4 v5
du_e_672 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_e_672 v0 v1 v2 v3 v4
  = coe
      du_codeC_588 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_ps_670 (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (coe du_bs_668 (coe v4)))
      (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v4))
-- Once.LinCore.VEmit.Emit.InFun._.go
d_go_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_go_674 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_go_674 v1 v2 v3 v4 v5 v6 v7 v8
du_go_674 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_go_674 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2380
                   (coe du_lab_446 (coe v1) (coe v5))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_588 (coe v0) (coe v1) (coe v2) (coe v3)
                      (coe du_ps_670 (coe v4)) (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v8))))
                (coe
                   du_go_674 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe addInt (coe (1 :: Integer)) (coe v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_codeC_588 (coe v0) (coe v1) (coe v2) (coe v3)
                         (coe du_ps_670 (coe v4)) (coe v6)
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v8))))
                   (coe v9)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsIn
d_paramsIn_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_paramsIn_690 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_paramsIn_690 v3 v5 v6
du_paramsIn_690 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_paramsIn_690 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_load'45'at_2500 (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
                   (coe du_sl_442 (coe v0) (coe v3)))
                (coe
                   du_paramsIn_690 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.ownerOf
d_ownerOf_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_ownerOf_700 ~v0 ~v1 v2 = du_ownerOf_700 v2
du_ownerOf_700 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_ownerOf_700 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v1
        -> coe MAlonzo.Code.Once.CCC.Label.d_owner_14 (coe v1)
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufOf
d_bufOf_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_bufOf_706 ~v0 ~v1 v2 = du_bufOf_706 v2
du_bufOf_706 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_bufOf_706 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_412 (coe v0)))
-- Once.LinCore.VEmit.Emit.frOf
d_frOf_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frOf_708 ~v0 ~v1 v2 = du_frOf_708 v2
du_frOf_708 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_frOf_708 v0
  = coe
      addInt
      (coe addInt (coe (1 :: Integer)) (coe du_bufOf_706 (coe v0)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe du_sizeF_412 (coe v0)))
-- Once.LinCore.VEmit.Emit.funC
d_funC_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_funC_714 ~v0 v1 v2 = du_funC_714 v1 v2
du_funC_714 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_funC_714 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2386
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1))
            (coe du_frOf_708 (coe v1))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mov'45'to'45'output_2432)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_store'45'at'45'slot_2442
               (coe du_bufOf_706 (coe v1)))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_paramsIn_690 (coe du_bufOf_706 (coe v1)) (coe (0 :: Integer))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v1)))
               (coe
                  du_bodyC_660 (coe v0)
                  (coe
                     du_ownerOf_700
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1)))
                  (coe du_bufOf_706 (coe v1)) (coe du_frOf_708 (coe v1)) (coe v1)))))
-- Once.LinCore.VEmit.Emit.funsC
d_funsC_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_funsC_718 ~v0 v1 v2 = du_funsC_718 v1 v2
du_funsC_718 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_funsC_718 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_funC_714 (coe v0) (coe v2))
             (coe du_funsC_718 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.progC
d_progC_724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
d_progC_724 ~v0 v1 v2 v3 = du_progC_724 v1 v2 v3
du_progC_724 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2430]
du_progC_724 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2494
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2392
            (coe du_frOf_708 (coe v1))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_2416)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_bodyC_660 (coe v0)
            (coe
               du_ownerOf_700
               (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1)))
            (coe du_bufOf_706 (coe v1)) (coe du_frOf_708 (coe v1)) (coe v1))
         (coe du_funsC_718 (coe v0) (coe v2)))
