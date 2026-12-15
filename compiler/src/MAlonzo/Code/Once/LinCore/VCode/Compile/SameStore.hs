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

module MAlonzo.Code.Once.LinCore.VCode.Compile.SameStore where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.SameStore._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameStore._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameStore._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameStore._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameStore._.VBlock.body
d_body_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VBlock.params
d_params_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_214 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.blocks
d_blocks_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.entry
d_entry_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.frame
d_frame_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.name
d_name_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore._.VFun.retw
d_retw_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Compile.SameStore.Fact
d_Fact_278 a0 = ()
data T_Fact_278 = C_fact_286 Integer Integer Integer
-- Once.LinCore.VCode.Compile.SameStore.memN
d_memN_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_288 ~v0 v1 v2 = du_memN_288 v1 v2
du_memN_288 :: Integer -> [Integer] -> Bool
du_memN_288 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v0) (coe v2)) (coe du_memN_288 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameStore.holds
d_holds_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_278] -> Integer -> Integer -> Integer -> Bool
d_holds_298 ~v0 v1 v2 v3 v4 = du_holds_298 v1 v2 v3 v4
du_holds_298 ::
  [T_Fact_278] -> Integer -> Integer -> Integer -> Bool
du_holds_298 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             C_fact_286 v6 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe eqInt (coe v7) (coe v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v8) (coe v2)) (coe eqInt (coe v6) (coe v3))))
                    (coe du_holds_298 (coe v5) (coe v1) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameStore.keepF
d_keepF_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> T_Fact_278 -> Bool
d_keepF_320 ~v0 v1 v2 = du_keepF_320 v1 v2
du_keepF_320 :: [Integer] -> T_Fact_278 -> Bool
du_keepF_320 v0 v1
  = case coe v1 of
      C_fact_286 v2 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_288 (coe v2) (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_288 (coe v3) (coe v0))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameStore.writes
d_writes_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_writes_330 ~v0 v1 = du_writes_330 v1
du_writes_330 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_writes_330 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.SameStore.after
d_after_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [T_Fact_278] -> [T_Fact_278]
d_after_374 ~v0 v1 v2 = du_after_374 v1 v2
du_after_374 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [T_Fact_278] -> [T_Fact_278]
du_after_374 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_writes_330 (coe v0))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
              (coe
                 MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                 (coe
                    du_keepF_320
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_300
                       (coe v0)))
                 v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v3) (coe v4))
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (coe
                      du_keepF_320
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                   v1)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe C_fact_286 (coe v3) (coe v4) (coe v5))
                   (coe
                      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                      (coe
                         du_keepF_320
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                      v1))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.SameStore.ss
d_ss_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_278] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_ss_388 ~v0 v1 v2 = du_ss_388 v1 v2
du_ss_388 ::
  [T_Fact_278] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
du_ss_388 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
                     (coe du_ss_388 (coe du_after_374 (coe v2) (coe v0)) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe du_holds_298 (coe v0) (coe v5) (coe v6) (coe v7))
                       (coe du_ss_388 (coe v0) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
                          (coe
                             du_ss_388 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                             (coe v3)))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameStore.sameF
d_sameF_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_sameF_430 ~v0 v1 = du_sameF_430 v1
du_sameF_430 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_sameF_430 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0))
      (coe
         du_ss_388 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v1))
                 (coe
                    du_ss_388 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v1)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0))
