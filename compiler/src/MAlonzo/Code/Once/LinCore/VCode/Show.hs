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

module MAlonzo.Code.Once.LinCore.VCode.Show where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Show._.VBlock
d_VBlock_14 a0 a1 = ()
-- Once.LinCore.VCode.Show._.VCode
d_VCode_18 a0 a1 = ()
-- Once.LinCore.VCode.Show._.VFun
d_VFun_20 a0 a1 = ()
-- Once.LinCore.VCode.Show._.VIns
d_VIns_24 a0 a1 = ()
-- Once.LinCore.VCode.Show._.VBlock.body
d_body_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_210 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Show._.VBlock.params
d_params_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.blocks
d_blocks_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.entry
d_entry_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.frame
d_frame_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.name
d_name_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.params
d_params_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Show._.VFun.retw
d_retw_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Show._.Sig
d_Sig_274 a0 = ()
-- Once.LinCore.VCode.Show._.Sig.info
d_info_280 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_280 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Show._.Sig.sA
d_sA_282 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_282 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Show._.Sig.sB
d_sB_284 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_284 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Show.nm
d_nm_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nm_286 ~v0 v1 = du_nm_286 v1
du_nm_286 :: Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nm_286 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("v" :: Data.Text.Text)
      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v0)
-- Once.LinCore.VCode.Show.nms
d_nms_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nms_290 ~v0 v1 = du_nms_290 v1
du_nms_290 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nms_290 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("(" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            MAlonzo.Code.Data.String.Base.d_intersperse_30
            ("," :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22 (coe du_nm_286) (coe v0)))
         (")" :: Data.Text.Text))
-- Once.LinCore.VCode.Show.opName
d_opName_294 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_opName_294 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_name_116
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
-- Once.LinCore.VCode.Show.showI
d_showI_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showI_298 ~v0 v1 = du_showI_298 v1
du_showI_298 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showI_298 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := " :: Data.Text.Text) (coe du_nm_286 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := [" :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_nm_286 (coe v2))
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      ("+" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                         ("]" :: Data.Text.Text)))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("[" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_nm_286 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("+" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         ("] := " :: Data.Text.Text) (coe du_nm_286 (coe v3))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := &[" :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_nm_286 (coe v2))
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      ("+" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                         ("]" :: Data.Text.Text)))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := alloc " :: Data.Text.Text)
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("free " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_nm_286 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v2)) (" := lit" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := tag " :: Data.Text.Text)
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1)) (" := code" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nms_290 (coe v3))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := " :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe
                      MAlonzo.Code.Data.String.Base.d_intersperse_30
                      ("." :: Data.Text.Text)
                      (MAlonzo.Code.Once.Spec.Name.d_parts_10
                         (coe
                            MAlonzo.Code.Once.SigOp.Info.d_name_116
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))))
                   (coe du_nms_290 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := nz " :: Data.Text.Text) (coe du_nm_286 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nm_286 (coe v1))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := z " :: Data.Text.Text) (coe du_nm_286 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nms_290 (coe v3))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := call" :: Data.Text.Text) (coe du_nms_290 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_nms_290 (coe v4))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (" := callc " :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_nm_286 (coe v1)) (coe du_nms_290 (coe v3))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("freec " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_nm_286 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_nm_286 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Show.showK
d_showK_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showK_376 ~v0 v1 = du_showK_376 v1
du_showK_376 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showK_376 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showI_298 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("\n" :: Data.Text.Text) (coe du_showK_376 (coe v2))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    jmp B" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_nms_290 (coe v2)) ("\n" :: Data.Text.Text)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    brt " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_nm_286 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" zero:B" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe du_nms_290 (coe v3))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (" else:B" :: Data.Text.Text)
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v4)
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe du_nms_290 (coe v5)) ("\n" :: Data.Text.Text))))))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    ret" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_nms_290 (coe v1)) ("\n" :: Data.Text.Text))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe ("    leave\n" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Show.showBs
d_showBs_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showBs_398 ~v0 v1 v2 = du_showBs_398 v1 v2
du_showBs_398 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showBs_398 v0 v1
  = case coe v1 of
      [] -> coe ("" :: Data.Text.Text)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("  B" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v0)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe
                      du_nms_290
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v2)))
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (":\n" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_showK_376
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v2)))
                         (coe
                            du_showBs_398 (coe addInt (coe (1 :: Integer)) (coe v0))
                            (coe v3))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Show.showF
d_showF_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showF_408 ~v0 v1 = du_showF_408 v1
du_showF_408 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showF_408 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("fun" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_nms_290
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (":\n" :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_showK_376
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (coe
                     du_showBs_398 (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
                  ("\n" :: Data.Text.Text)))))
