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
import qualified MAlonzo.Code.Once.LinCore.VAlloc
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
d_Kind_282 a0 a1 = ()
data T_Kind_282 = C_k'45'reg_284 | C_k'45'mem_286 | C_k'45'none_288
-- Once.LinCore.VEmit.Emit.kind
d_kind_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_282
d_kind_292 ~v0 ~v1 ~v2 v3 = du_kind_292 v3
du_kind_292 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_282
du_kind_292 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_288
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_288
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_284
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_284
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_286
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_286
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.maxN
d_maxN_294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  [Integer] -> Integer
d_maxN_294 ~v0 ~v1 v2 = du_maxN_294 v2
du_maxN_294 :: [Integer] -> Integer
du_maxN_294 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe du_maxN_294 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.namesI
d_namesI_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_namesI_300 ~v0 ~v1 v2 = du_namesI_300 v2
du_namesI_300 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_namesI_300 v0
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
d_bufI_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
d_bufI_368 ~v0 ~v1 v2 = du_bufI_368 v2
du_bufI_368 :: MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> Integer
du_bufI_368 v0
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
d_sizeC_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_392 ~v0 ~v1 v2 = du_sizeC_392 v2
du_sizeC_392 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_392 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_maxN_294 (coe du_namesI_300 (coe v1)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_sizeC_392 (coe v2))))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe du_bufI_368 (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_sizeC_392 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_maxN_294 (coe v2))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_maxN_294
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
             (coe du_maxN_294 (coe v1))
             (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.sizeF
d_sizeF_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeF_416 ~v0 ~v1 v2 = du_sizeF_416 v2
du_sizeF_416 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeF_416 v0
  = coe
      du_go_424
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               du_maxN_294
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_sizeC_392
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))))
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_sizeC_392
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0))))))
-- Once.LinCore.VEmit.Emit._.go
d_go_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_424 ~v0 ~v1 ~v2 v3 v4 = du_go_424 v3 v4
du_go_424 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_424 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_go_424 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_maxN_294
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            du_sizeC_392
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
                            du_sizeC_392
                            (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v2)))))
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.sl
d_sl_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_sl_448 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_sl_448 v3 v5 v6
du_sl_448 :: Integer -> (Integer -> Integer) -> Integer -> Integer
du_sl_448 v0 v1 v2
  = coe addInt (coe addInt (coe (1 :: Integer)) (coe v1 v2)) (coe v0)
-- Once.LinCore.VEmit.Emit.InFun.lab
d_lab_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_lab_452 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 = du_lab_452 v2 v6
du_lab_452 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_lab_452 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Label.C_mkLabelId_20 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.VEmit.Emit.InFun.toBuf
d_toBuf_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_toBuf_456 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_toBuf_456 v3 v5 v6 v7
du_toBuf_456 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_toBuf_456 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v0) (coe v1) (coe v4))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v2)))
                (coe
                   du_toBuf_456 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.fromBuf
d_fromBuf_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_fromBuf_466 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7
  = du_fromBuf_466 v3 v5 v6 v7
du_fromBuf_466 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_fromBuf_466 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v2)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v0) (coe v1) (coe v4))))
                (coe
                   du_fromBuf_466 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.differ
d_differ_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_differ_476 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7
  = du_differ_476 v3 v5 v6 v7
du_differ_476 ::
  Integer ->
  (Integer -> Integer) ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_differ_476 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v2)
      (:) v4 v5
        -> case coe v3 of
             []
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3)
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       eqInt (coe du_sl_448 (coe v0) (coe v1) (coe v4))
                       (coe du_sl_448 (coe v0) (coe v1) (coe v6)))
                    (coe du_differ_476 (coe v0) (coe v1) (coe v5) (coe v7))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_differ_476 (coe v0) (coe v1) (coe v5) (coe v7))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe du_differ_476 (coe v0) (coe v1) (coe v5) (coe v7)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.jumpTo
d_jumpTo_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_jumpTo_494 ~v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8
  = du_jumpTo_494 v2 v3 v5 v6 v7 v8
du_jumpTo_494 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_jumpTo_494 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_toBuf_456 (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_differ_476 (coe v1) (coe v2) (coe v5) (coe v3 v4))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_fromBuf_466 (coe v1) (coe v2) (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe du_differ_476 (coe v1) (coe v2) (coe v5) (coe v3 v4))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2664
                  (coe du_lab_452 (coe v0) (coe v4))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VEmit.Emit.InFun.argC
d_argC_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_282 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_argC_504 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_argC_504 v3 v5 v6 v7
du_argC_504 ::
  Integer ->
  (Integer -> Integer) ->
  T_Kind_282 ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_argC_504 v0 v1 v2 v3
  = case coe v2 of
      C_k'45'reg_284
        -> case coe v3 of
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
                       (coe v3))
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                             (coe du_sl_448 (coe v0) (coe v1) (coe v4))))
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_286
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
      C_k'45'none_288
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
d_ansC_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_282 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_ansC_512 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_ansC_512 v6 v7
du_ansC_512 ::
  T_Kind_282 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_ansC_512 v0 v1
  = case coe v0 of
      C_k'45'reg_284 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_k'45'mem_286
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_k'45'none_288 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.outC
d_outC_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  T_Kind_282 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_outC_520 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_outC_520 v3 v5 v6 v7 v8
du_outC_520 ::
  Integer ->
  (Integer -> Integer) ->
  T_Kind_282 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_outC_520 v0 v1 v2 v3 v4
  = case coe v2 of
      C_k'45'reg_284
        -> case coe v4 of
             [] -> coe v4
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                          (coe du_sl_448 (coe v0) (coe v1) (coe v5))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_286
        -> coe du_fromBuf_466 (coe v0) (coe v1) (coe v3) (coe v4)
      C_k'45'none_288 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.callArea
d_callArea_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_callArea_536 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_callArea_536 v3 v5 v6
du_callArea_536 ::
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_callArea_536 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_toBuf_456 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2))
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
d_insC_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_insC_540 ~v0 v1 ~v2 v3 ~v4 v5 v6 = du_insC_540 v1 v3 v5 v6
du_insC_540 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_insC_540 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_sl_448 (coe v1) (coe v2) (coe v5))
                (coe du_sl_448 (coe v1) (coe v2) (coe v4)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v5))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v5))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v6)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v6))))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v5))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2728
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v6))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2756
                (coe v5))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2762
                   (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v4 v6)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v5))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2730 (coe v5))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2738 (coe v5))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_toBuf_456 (coe v1) (coe v2) (coe (0 :: Integer)) (coe v5))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_argC_504 (coe v1) (coe v2)
                   (coe
                      du_kind_292
                      (coe
                         MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v4))))
                   (coe v5))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_ansC_512
                      (coe
                         du_kind_292
                         (coe
                            MAlonzo.Code.Once.SigOp.Info.d_conB_122
                            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v4))))
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2752
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v4))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v4))
                         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v4)))
                      (coe
                         du_outC_520 (coe v1) (coe v2)
                         (coe
                            du_kind_292
                            (coe
                               MAlonzo.Code.Once.SigOp.Info.d_conB_122
                               (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v4))))
                         (coe MAlonzo.Code.Data.List.Base.du_length_268 v5) (coe v6)))))
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v5))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2758)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                         (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_callArea_536 (coe v1) (coe v2) (coe v5))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2672
                      (coe v4)))
                (coe
                   du_fromBuf_466 (coe v1) (coe v2) (coe (0 :: Integer)) (coe v6)))
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v1) (coe v2) (coe v4))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2728
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                      (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v5 (1 :: Integer)))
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
                         (coe du_callArea_536 (coe v1) (coe v2) (coe v6))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2746)
                            (coe
                               du_fromBuf_466 (coe v1) (coe v2) (coe (0 :: Integer))
                               (coe v7)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.codeC
d_codeC_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_codeC_614 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_codeC_614 v1 v2 v3 v4 v5 v6 v7 v8
du_codeC_614 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_codeC_614 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_insC_540 (coe v0) (coe v2) (coe v4) (coe v8))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_614 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v9))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   du_codeC_614 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v9)))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_jumpTo_494 (coe v1) (coe v2) (coe v4) (coe v5) (coe v8)
                (coe v9))
             (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v8 v9 v10 v11 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2726
                      (coe du_sl_448 (coe v2) (coe v4) (coe v8)))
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
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2666
                            (coe du_lab_452 (coe v1) (coe v6))))
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_jumpTo_494 (coe v1) (coe v2) (coe v4) (coe v5) (coe v11)
                            (coe v12))
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2662
                                  (coe du_lab_452 (coe v1) (coe v6))))
                            (coe
                               du_jumpTo_494 (coe v1) (coe v2) (coe v4) (coe v5) (coe v9)
                               (coe v10)))))))
             (coe addInt (coe (1 :: Integer)) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714 (coe v2)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe du_retOut_658 (coe v2) (coe v4) (coe (0 :: Integer)) (coe v8))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2670 (coe v3)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2676))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun._.retOut
d_retOut_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  (Integer -> [Integer]) ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_retOut_658 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 v9 v10
  = du_retOut_658 v3 v5 v9 v10
du_retOut_658 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_retOut_658 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v0) (coe v1) (coe v4))))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v2)))
                (coe
                   du_retOut_658 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsAt
d_paramsAt_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
d_paramsAt_672 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_paramsAt_672 v6 v7
du_paramsAt_672 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
du_paramsAt_672 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_paramsAt_672 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.bodyC
d_bodyC_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_bodyC_686 ~v0 v1 v2 v3 v4 v5 v6 = du_bodyC_686 v1 v2 v3 v4 v5 v6
du_bodyC_686 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_bodyC_686 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_e_698 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
      (coe
         du_go_700 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_e_698 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
         (coe du_bs_694 (coe v5)))
-- Once.LinCore.VEmit.Emit.InFun._.bs
d_bs_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_bs_694 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_bs_694 v6
du_bs_694 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
du_bs_694 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VEmit.Emit.InFun._.ps
d_ps_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
d_ps_696 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_ps_696 v6
du_ps_696 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> [Integer]
du_ps_696 v0 = coe du_paramsAt_672 (coe du_bs_694 (coe v0))
-- Once.LinCore.VEmit.Emit.InFun._.e
d_e_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_e_698 ~v0 v1 v2 v3 v4 v5 v6 = du_e_698 v1 v2 v3 v4 v5 v6
du_e_698 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_e_698 v0 v1 v2 v3 v4 v5
  = coe
      du_codeC_614 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_ps_696 (coe v5))
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (coe du_bs_694 (coe v5)))
      (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v5))
-- Once.LinCore.VEmit.Emit.InFun._.go
d_go_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_go_700 ~v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_go_700 v1 v2 v3 v4 v5 v6 v7 v8 v9
du_go_700 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_go_700 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      [] -> coe v8
      (:) v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2662
                   (coe du_lab_452 (coe v1) (coe v6))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_codeC_614 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe du_ps_696 (coe v5)) (coe v7)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v9))))
                (coe
                   du_go_700 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe addInt (coe (1 :: Integer)) (coe v6))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_codeC_614 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                         (coe du_ps_696 (coe v5)) (coe v7)
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v9))))
                   (coe v10)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.InFun.paramsIn
d_paramsIn_716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_paramsIn_716 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7
  = du_paramsIn_716 v3 v5 v6 v7
du_paramsIn_716 ::
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_paramsIn_716 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2742
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2724
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2716
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v2)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2744
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2714
                      (coe du_sl_448 (coe v0) (coe v1) (coe v4))))
                (coe
                   du_paramsIn_716 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.ownerOf
d_ownerOf_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_ownerOf_726 ~v0 ~v1 v2 = du_ownerOf_726 v2
du_ownerOf_726 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_ownerOf_726 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v1
        -> coe MAlonzo.Code.Once.CCC.Label.d_owner_14 (coe v1)
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.bufOf
d_bufOf_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_bufOf_732 ~v0 ~v1 v2 = du_bufOf_732 v2
du_bufOf_732 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_bufOf_732 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_sizeF_416 (coe v0)))
-- Once.LinCore.VEmit.Emit.frOf
d_frOf_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frOf_734 ~v0 ~v1 v2 = du_frOf_734 v2
du_frOf_734 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
du_frOf_734 v0
  = coe
      addInt
      (coe addInt (coe (1 :: Integer)) (coe du_bufOf_732 (coe v0)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe MAlonzo.Code.Once.LinCore.VAlloc.du_allocF_736 (coe v0)))
-- Once.LinCore.VEmit.Emit.colOf
d_colOf_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> Integer
d_colOf_740 ~v0 ~v1 v2 = du_colOf_740 v2
du_colOf_740 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer -> Integer
du_colOf_740 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe MAlonzo.Code.Once.LinCore.VAlloc.du_allocF_736 (coe v0))
-- Once.LinCore.VEmit.Emit.funC
d_funC_744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_funC_744 ~v0 v1 v2 = du_funC_744 v1 v2
du_funC_744 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_funC_744 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2668
            (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1))
            (coe du_frOf_734 (coe v1))))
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
                  (coe du_bufOf_732 (coe v1))))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  du_paramsIn_716 (coe du_bufOf_732 (coe v1))
                  (coe du_colOf_740 (coe v1)) (coe (0 :: Integer))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v1)))
               (coe
                  du_bodyC_686 (coe v0)
                  (coe
                     du_ownerOf_726
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1)))
                  (coe du_bufOf_732 (coe v1)) (coe du_frOf_734 (coe v1))
                  (coe du_colOf_740 (coe v1)) (coe v1)))))
-- Once.LinCore.VEmit.Emit.funsC
d_funsC_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_funsC_748 ~v0 v1 v2 = du_funsC_748 v1 v2
du_funsC_748 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_funsC_748 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_funC_744 (coe v0) (coe v2))
             (coe du_funsC_748 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VEmit.Emit.progC
d_progC_754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
d_progC_754 ~v0 v1 v2 v3 = du_progC_754 v1 v2 v3
du_progC_754 ::
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VFun_158] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2740]
du_progC_754 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2674
            (coe du_frOf_734 (coe v1))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_start'45'stack'45'words_2698)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_bodyC_686 (coe v0)
            (coe
               du_ownerOf_726
               (coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v1)))
            (coe du_bufOf_732 (coe v1)) (coe du_frOf_734 (coe v1))
            (coe du_colOf_740 (coe v1)) (coe v1))
         (coe du_funsC_748 (coe v0) (coe v2)))
