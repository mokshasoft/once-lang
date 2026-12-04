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
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.VCheck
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
-- Once.LinCore.VEmit.labOf
d_labOf_276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_labOf_276 ~v0 v1 v2 = du_labOf_276 v1 v2
du_labOf_276 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_labOf_276 v0 v1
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
-- Once.LinCore.VEmit.Emit.Kind
d_Kind_294 a0 a1 a2 = ()
data T_Kind_294 = C_k'45'reg_296 | C_k'45'mem_298 | C_k'45'none_300
-- Once.LinCore.VEmit.Emit.kind
d_kind_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_294
d_kind_304 ~v0 ~v1 ~v2 ~v3 v4 = du_kind_304 v4
du_kind_304 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_294
du_kind_304 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_300
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_300
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_296
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_296
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_298
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_298
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.maxN
d_maxN_306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer -> [Integer] -> Integer
d_maxN_306 ~v0 ~v1 ~v2 v3 = du_maxN_306 v3
du_maxN_306 :: [Integer] -> Integer
du_maxN_306 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe du_maxN_306 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.namesI
d_namesI_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_namesI_312 ~v0 ~v1 ~v2 v3 = du_namesI_312 v3
du_namesI_312 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_namesI_312 v0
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
d_bufI_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
d_bufI_380 ~v0 ~v1 ~v2 v3 = du_bufI_380 v3
du_bufI_380 :: MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
du_bufI_380 v0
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
d_sizeC_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_404 ~v0 ~v1 ~v2 v3 = du_sizeC_404 v3
du_sizeC_404 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_404 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_maxN_306 (coe du_namesI_312 (coe v1)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_sizeC_404 (coe v2))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_bufI_380 (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_sizeC_404 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_306 (coe v2))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_maxN_306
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
             (coe du_maxN_306 (coe v1))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeBs
d_sizeBs_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_428 ~v0 ~v1 ~v2 v3 v4 = du_sizeBs_428 v3 v4
du_sizeBs_428 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_428 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_sizeBs_428 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_maxN_306
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            du_sizeC_404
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
                            du_sizeC_404
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeF
d_sizeF_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_440 ~v0 ~v1 ~v2 v3 = du_sizeF_440 v3
du_sizeF_440 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_440 v0
  = coe
      du_sizeBs_428
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               du_maxN_306
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_sizeC_404
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_sizeC_404
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0))))))
-- Once.LinCore.VEmit.Emit.InFun.sl
d_sl_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_sl_456 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_sl_456 v4 v6 v7
du_sl_456 :: Integer -> (Integer -> Integer) -> Integer -> Integer
du_sl_456 v0 v1 v2
  = coe addInt (coe addInt (coe (1 :: Integer)) (coe v1 v2)) (coe v0)
-- Once.LinCore.VEmit.Emit.InFun.inReg
d_inReg_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Bool
d_inReg_460 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 = du_inReg_460 v2 v6 v7
du_inReg_460 :: Integer -> (Integer -> Integer) -> Integer -> Bool
du_inReg_460 v0 v1 v2 = coe ltInt (coe v1 v2) (coe v0)
-- Once.LinCore.VEmit.Emit.InFun.gp
d_gp_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_gp_464 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_gp_464 v6 v7
du_gp_464 ::
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
du_gp_464 v0 v1
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0 v1)
-- Once.LinCore.VEmit.Emit.InFun.locN
d_locN_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_locN_468 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 = du_locN_468 v2 v4 v6 v7
du_locN_468 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_locN_468 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v3)) (coe v2 v3)
      (coe addInt (coe du_sl_456 (coe v1) (coe v2) (coe v3)) (coe v0))
-- Once.LinCore.VEmit.Emit.InFun.get
d_get_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740
d_get_472 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_get_472 v2 v4 v6 v7 v8
du_get_472 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740
du_get_472 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v4))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
            (coe du_gp_464 (coe v2) (coe v4)))
         (coe v3))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
               (coe du_sl_456 (coe v1) (coe v2) (coe v4))))
         (coe v3))
-- Once.LinCore.VEmit.Emit.InFun.put
d_put_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_put_478 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 = du_put_478 v2 v4 v6 v7
du_put_478 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_put_478 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
            (coe du_gp_464 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
               (coe du_sl_456 (coe v1) (coe v2) (coe v3))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VEmit.Emit.InFun.into
d_into_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2720 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_into_482 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_into_482 v2 v4 v6 v7 v8
du_into_482 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2720 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_into_482 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742 (coe v4)
            (coe du_gp_464 (coe v2) (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742 (coe v4)
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                  (coe du_sl_456 (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.toSlot
d_toSlot_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_toSlot_488 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_toSlot_488 v2 v4 v6 v7 v8
du_toSlot_488 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_toSlot_488 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
            (coe du_gp_464 (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v4)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                  (coe du_sl_456 (coe v1) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v4)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.fromSlot
d_fromSlot_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_fromSlot_494 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_fromSlot_494 v2 v4 v6 v7 v8
du_fromSlot_494 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_fromSlot_494 v0 v1 v2 v3 v4
  = coe
      du_into_482 (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v3)))
-- Once.LinCore.VEmit.Emit.InFun.base
d_base_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_base_500 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 = du_base_500 v2 v4 v6 v7
du_base_500 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_base_500 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_inReg_460 (coe v0) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe du_gp_464 (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                     (coe du_sl_456 (coe v1) (coe v2) (coe v3))))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
-- Once.LinCore.VEmit.Emit.InFun.lab
d_lab_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_504 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 = du_lab_504 v3 v7
du_lab_504 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_504 v0 v1 = coe du_labOf_276 (coe v0) (coe v1)
-- Once.LinCore.VEmit.Emit.InFun.toBuf
d_toBuf_508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_toBuf_508 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_toBuf_508 v2 v4 v6 v7 v8
du_toBuf_508 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_toBuf_508 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toSlot_488 (coe v0) (coe v1) (coe v2) (coe v5) (coe v3))
             (coe
                du_toBuf_508 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.fromBuf
d_fromBuf_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_fromBuf_518 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_fromBuf_518 v2 v4 v6 v7 v8
du_fromBuf_518 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_fromBuf_518 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_fromSlot_494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe
                du_fromBuf_518 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.differ
d_differ_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_528 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_differ_528 v2 v4 v6 v7 v8
du_differ_528 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_528 v0 v1 v2 v3 v4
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
                       eqInt (coe du_locN_468 (coe v0) (coe v1) (coe v2) (coe v5))
                       (coe du_locN_468 (coe v0) (coe v1) (coe v2) (coe v7)))
                    (coe du_differ_528 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_differ_528 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe du_differ_528 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.jumpTo
d_jumpTo_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_jumpTo_546 ~v0 ~v1 v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_jumpTo_546 v2 v3 v4 v6 v7 v8 v9
du_jumpTo_546 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_jumpTo_546 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_508 (coe v0) (coe v2) (coe v3) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               du_differ_528 (coe v0) (coe v2) (coe v3) (coe v6) (coe v4 v5))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_fromBuf_518 (coe v0) (coe v2) (coe v3) (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_differ_528 (coe v0) (coe v2) (coe v3) (coe v6) (coe v4 v5))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2664
                  (coe du_lab_504 (coe v1) (coe v5))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.argC
d_argC_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_294 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_argC_556 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_argC_556 v2 v4 v6 v7 v8
du_argC_556 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_294 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_argC_556 v0 v1 v2 v3 v4
  = case coe v3 of
      C_k'45'reg_296
        -> case coe v4 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                          (coe (0 :: Integer)))
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                       (coe v4))
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       du_get_472 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_298
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_k'45'none_300
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                   (coe (0 :: Integer)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.ansC
d_ansC_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_294 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_ansC_564 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 = du_ansC_564 v7 v8
du_ansC_564 ::
  T_Kind_294 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_ansC_564 v0 v1
  = case coe v0 of
      C_k'45'reg_296 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_298
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_300 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.outC
d_outC_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_294 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_outC_572 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9
  = du_outC_572 v2 v4 v6 v7 v8 v9
du_outC_572 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_294 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_outC_572 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_k'45'reg_296
        -> case coe v5 of
             [] -> coe v5
             (:) v6 v7 -> coe du_put_478 (coe v0) (coe v1) (coe v2) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_298
        -> coe du_fromBuf_518 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      C_k'45'none_300 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.callArea
d_callArea_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_callArea_588 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7
  = du_callArea_588 v2 v4 v6 v7
du_callArea_588 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_callArea_588 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_508 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
               (coe (0 :: Integer)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.insC
d_insC_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_insC_592 ~v0 v1 v2 ~v3 v4 ~v5 v6 v7 = du_insC_592 v1 v2 v4 v6 v7
du_insC_592 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_insC_592 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_locN_468 (coe v1) (coe v2) (coe v3) (coe v6))
                (coe du_locN_468 (coe v1) (coe v2) (coe v3) (coe v5)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_460 (coe v1) (coe v3) (coe v6))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_inReg_460 (coe v1) (coe v3) (coe v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                            (coe du_gp_464 (coe v3) (coe v6)))
                         (coe du_gp_464 (coe v3) (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                         (coe du_gp_464 (coe v3) (coe v6))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                            (coe du_sl_456 (coe v2) (coe v3) (coe v5))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   du_into_482 (coe v1) (coe v2) (coe v3) (coe v5)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_456 (coe v2) (coe v3) (coe v6))))))
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v6)))
             (coe
                du_into_482 (coe v1) (coe v2) (coe v3) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v6)))
                      (coe v7))))
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v5)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_460 (coe v1) (coe v3) (coe v7))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe du_gp_464 (coe v3) (coe v7))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v5)))
                         (coe v6)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                            (coe du_sl_456 (coe v2) (coe v3) (coe v7))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v5)))
                            (coe v6)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v6)))
             (coe
                du_into_482 (coe v1) (coe v2) (coe v3) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2728
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe du_base_500 (coe v1) (coe v2) (coe v3) (coe v6)))
                   (coe v7)))
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2756
                (coe v6))
             (coe du_put_478 (coe v1) (coe v2) (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_472 (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2762
                   (coe v6))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v5 v7)
             (coe du_put_478 (coe v1) (coe v2) (coe v3) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v5 v6
        -> coe
             du_into_482 (coe v1) (coe v2) (coe v3) (coe v5)
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2730 (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v5 v6
        -> coe
             du_into_482 (coe v1) (coe v2) (coe v3) (coe v5)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2738 (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_toBuf_508 (coe v1) (coe v2) (coe v3) (coe (0 :: Integer))
                (coe v6))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_argC_556 (coe v1) (coe v2) (coe v3)
                   (coe
                      du_kind_304
                      (coe
                         MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v5))))
                   (coe v6))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_ansC_564
                      (coe
                         du_kind_304
                         (coe
                            MAlonzo.Code.Once.SigOp.Info.d_conB_122
                            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v5))))
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v6))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2752
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v5))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v5))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v5)))
                      (coe
                         du_outC_572 (coe v1) (coe v2) (coe v3)
                         (coe
                            du_kind_304
                            (coe
                               MAlonzo.Code.Once.SigOp.Info.d_conB_122
                               (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v5))))
                         (coe MAlonzo.Code.Data.List.Base.du_length_268 v6) (coe v7)))))
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_472 (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2758)
                (coe du_put_478 (coe v1) (coe v2) (coe v3) (coe v5)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_callArea_588 (coe v1) (coe v2) (coe v3) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2672
                      (coe v5)))
                (coe
                   du_fromBuf_518 (coe v1) (coe v2) (coe v3) (coe (0 :: Integer))
                   (coe v7)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_get_472 (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2728
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v6 (1 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2754)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe du_callArea_588 (coe v1) (coe v2) (coe v3) (coe v7))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2746)
                            (coe
                               du_fromBuf_518 (coe v1) (coe v2) (coe v3) (coe (0 :: Integer))
                               (coe v8)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.retOut
d_retOut_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_retOut_672 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_retOut_672 v2 v4 v6 v7 v8
du_retOut_672 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_retOut_672 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inReg_460 (coe v0) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe du_gp_464 (coe v2) (coe v5))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                            (coe du_sl_456 (coe v1) (coe v2) (coe v5))))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                du_retOut_672 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.codeC
d_codeC_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_682 ~v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_codeC_682 v1 v2 v3 v4 v5 v6 v7 v8 v9
du_codeC_682 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_codeC_682 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_insC_592 (coe v0) (coe v1) (coe v3) (coe v5) (coe v9))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v7) (coe v10))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   du_codeC_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v10)))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_jumpTo_546 (coe v1) (coe v2) (coe v3) (coe v5) (coe v6) (coe v9)
                (coe v10))
             (coe v7)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v9 v10 v11 v12 v13
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_inReg_460 (coe v1) (coe v5) (coe v9))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                         (coe du_gp_464 (coe v5) (coe v9))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                            (coe (0 :: Integer))))
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                               (coe (0 :: Integer)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                            (coe du_sl_456 (coe v3) (coe v5) (coe v9)))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2666
                            (coe du_lab_504 (coe v2) (coe v7))))
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_jumpTo_546 (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                            (coe v12) (coe v13))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2662
                                  (coe du_lab_504 (coe v2) (coe v7))))
                            (coe
                               du_jumpTo_546 (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                               (coe v10) (coe v11)))))))
             (coe addInt (coe (1 :: Integer)) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v3)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_retOut_672 (coe v1) (coe v3) (coe v5) (coe (0 :: Integer))
                      (coe v9))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2670 (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe v7)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2676))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsAt
d_paramsAt_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
d_paramsAt_726 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_paramsAt_726 v7 v8
du_paramsAt_726 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
du_paramsAt_726 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_726 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.bodyC
d_bodyC_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_bodyC_740 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_bodyC_740 v1 v2 v3 v4 v5 v6 v7
du_bodyC_740 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_bodyC_740 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_e_752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6)))
      (coe
         du_go_754 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_e_752 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6)))
         (coe du_bs_748 (coe v6)))
-- Once.LinCore.VEmit.Emit.InFun._.bs
d_bs_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_bs_748 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_bs_748 v7
du_bs_748 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
du_bs_748 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VEmit.Emit.InFun._.ps
d_ps_750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
d_ps_750 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_ps_750 v7
du_ps_750 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
du_ps_750 v0 = coe du_paramsAt_726 (coe du_bs_748 (coe v0))
-- Once.LinCore.VEmit.Emit.InFun._.e
d_e_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_e_752 ~v0 v1 v2 v3 v4 v5 v6 v7 = du_e_752 v1 v2 v3 v4 v5 v6 v7
du_e_752 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_e_752 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_codeC_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe du_ps_750 (coe v6))
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (coe du_bs_748 (coe v6)))
      (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v6))
-- Once.LinCore.VEmit.Emit.InFun._.go
d_go_754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_go_754 ~v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_go_754 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_go_754 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_go_754 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      [] -> coe v9
      (:) v10 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2662
                   (coe du_lab_504 (coe v2) (coe v7))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe du_ps_750 (coe v6)) (coe v8)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v10))))
                (coe
                   du_go_754 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe addInt (coe (1 :: Integer)) (coe v7))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_codeC_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                         (coe du_ps_750 (coe v6)) (coe v8)
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v10))))
                   (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsIn
d_paramsIn_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_paramsIn_770 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8
  = du_paramsIn_770 v2 v4 v6 v7 v8
du_paramsIn_770 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_paramsIn_770 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_into_482 (coe v0) (coe v1) (coe v2) (coe v5)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v3))))
             (coe
                du_paramsIn_770 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufOf
d_bufOf_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_bufOf_780 ~v0 ~v1 ~v2 v3 = du_bufOf_780 v3
du_bufOf_780 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_bufOf_780 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_440 (coe v0)))
-- Once.LinCore.VEmit.Emit.frOf
d_frOf_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frOf_782 ~v0 ~v1 v2 v3 = du_frOf_782 v2 v3
du_frOf_782 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_frOf_782 v0 v1
  = coe
      addInt
      (coe addInt (coe (1 :: Integer)) (coe du_bufOf_780 (coe v1)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCheck.du_allocV_238 (coe v0) (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (1 :: Integer) v0))
-- Once.LinCore.VEmit.Emit.colOf
d_colOf_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> Integer
d_colOf_788 ~v0 ~v1 v2 v3 v4 = du_colOf_788 v2 v3 v4
du_colOf_788 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> Integer
du_colOf_788 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Once.LinCore.VCheck.du_allocV_238 (coe v0) (coe v1))
            v2)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCheck.du_allocV_238 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCheck.du_allocV_238 (coe v0) (coe v1))
         v2)
      (coe (0 :: Integer))
-- Once.LinCore.VEmit.Emit.funC
d_funC_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_funC_796 ~v0 v1 v2 v3 = du_funC_796 v1 v2 v3
du_funC_796 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_funC_796 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2668
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v2))
            (coe du_frOf_782 (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2722
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                  (coe du_bufOf_780 (coe v2))))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_paramsIn_770 (coe v1) (coe du_bufOf_780 (coe v2))
                  (coe du_colOf_788 (coe v1) (coe v2)) (coe (0 :: Integer))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v2)))
               (coe
                  du_bodyC_740 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v2))
                  (coe du_bufOf_780 (coe v2)) (coe du_frOf_782 (coe v1) (coe v2))
                  (coe du_colOf_788 (coe v1) (coe v2)) (coe v2)))))
-- Once.LinCore.VEmit.Emit.funsC
d_funsC_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_funsC_800 ~v0 v1 v2 v3 = du_funsC_800 v1 v2 v3
du_funsC_800 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_funsC_800 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_funC_796 (coe v0) (coe v1) (coe v3))
             (coe du_funsC_800 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.progC
d_progC_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_progC_806 ~v0 v1 v2 v3 v4 = du_progC_806 v1 v2 v3 v4
du_progC_806 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_progC_806 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2674
            (coe du_frOf_782 (coe v1) (coe v2))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_2698)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_bodyC_740 (coe v0) (coe v1)
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v2))
            (coe du_bufOf_780 (coe v2)) (coe du_frOf_782 (coe v1) (coe v2))
            (coe du_colOf_788 (coe v1) (coe v2)) (coe v2))
         (coe du_funsC_800 (coe v0) (coe v1) (coe v3)))
