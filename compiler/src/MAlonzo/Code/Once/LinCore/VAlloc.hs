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

module MAlonzo.Code.Once.LinCore.VAlloc where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.VCode
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VAlloc._.VBlock
d_VBlock_12 a0 a1 = ()
-- Once.LinCore.VAlloc._.VCode
d_VCode_16 a0 a1 = ()
-- Once.LinCore.VAlloc._.VFun
d_VFun_18 a0 a1 = ()
-- Once.LinCore.VAlloc._.VIns
d_VIns_22 a0 a1 = ()
-- Once.LinCore.VAlloc._.VBlock.body
d_body_204 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126
d_body_204 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v0)
-- Once.LinCore.VAlloc._.VBlock.params
d_params_206 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 -> [AgdaAny]
d_params_206 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v0)
-- Once.LinCore.VAlloc._.VFun.blocks
d_blocks_222 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150]
d_blocks_222 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0)
-- Once.LinCore.VAlloc._.VFun.entry
d_entry_224 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126
d_entry_224 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)
-- Once.LinCore.VAlloc._.VFun.frame
d_frame_226 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> Integer
d_frame_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_182 (coe v0)
-- Once.LinCore.VAlloc._.VFun.name
d_name_228 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_180 (coe v0)
-- Once.LinCore.VAlloc._.VFun.params
d_params_230 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> [AgdaAny]
d_params_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0)
-- Once.LinCore.VAlloc.memN
d_memN_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_262 ~v0 v1 = du_memN_262 v1
du_memN_262 :: Integer -> [Integer] -> Bool
du_memN_262 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VAlloc.unionN
d_unionN_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_268 ~v0 v1 v2 = du_unionN_268 v1 v2
du_unionN_268 :: [Integer] -> [Integer] -> [Integer]
du_unionN_268 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_262 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VAlloc.minusN
d_minusN_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_278 ~v0 v1 v2 = du_minusN_278 v1 v2
du_minusN_278 :: [Integer] -> [Integer] -> [Integer]
du_minusN_278 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_262 v2 v1))
      v0
-- Once.LinCore.VAlloc.useI
d_useI_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_useI_286 ~v0 v1 = du_useI_286 v1
du_useI_286 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_useI_286 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vlit_74 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_vtag_80 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_vcode_84 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.C_vfreec_122 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.defI
d_defI_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_defI_288 ~v0 v1 = du_defI_288 v1
du_defI_288 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_defI_288 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vld_40 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vst_48 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_vaddr_56 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_valloc_62 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vfree_68 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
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
      MAlonzo.Code.Once.LinCore.VCode.C_vop_92 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.C_vnz_98 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v1 v2 v3 v4 -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.C_vfreec_122 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.copyOf
d_copyOf_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_copyOf_434 ~v0 v1 = du_copyOf_434 v1
du_copyOf_434 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_copyOf_434 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VAlloc.Edges
d_Edges_442 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_442 = erased
-- Once.LinCore.VAlloc.pairs
d_pairs_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_444 ~v0 v1 v2 = du_pairs_444 v1 v2
du_pairs_444 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_444 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.List.Base.du_concatMap_246
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe eqInt (coe v2) (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe v1)))
      (coe v0)
-- Once.LinCore.VAlloc.Walk.jlive
d_jlive_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_460 ~v0 v1 v2 v3 v4 = du_jlive_460 v1 v2 v3 v4
du_jlive_460 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_460 v0 v1 v2 v3
  = coe
      du_unionN_268 (coe v3) (coe du_minusN_278 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VAlloc.Walk.atCall
d_atCall_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer] -> [Integer]
d_atCall_466 ~v0 ~v1 ~v2 v3 v4 = du_atCall_466 v3 v4
du_atCall_466 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer] -> [Integer]
du_atCall_466 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.C_vcall_104 v3 v4 v5
           -> coe du_minusN_278 (coe v1) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.C_vcallc_114 v3 v4 v5 v6
           -> coe du_minusN_278 (coe v1) (coe v6)
         _ -> coe v2)
-- Once.LinCore.VAlloc.Walk.walkI
d_walkI_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_490 ~v0 ~v1 ~v2 v3 v4 = du_walkI_490 v3 v4
du_walkI_490 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_490 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       du_unionN_268 (coe du_useI_286 (coe v0))
                       (coe du_minusN_278 (coe v2) (coe du_defI_288 (coe v0))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             du_pairs_444 (coe du_defI_288 (coe v0))
                             (coe du_minusN_278 (coe v2) (coe du_copyOf_434 (coe v0))))
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe
                                du_pairs_444 (coe du_defI_288 (coe v0)) (coe du_defI_288 (coe v0)))
                             (coe v4)))
                       (coe du_unionN_268 (coe du_atCall_466 (coe v0) (coe v2)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Walk.walk3
d_walk3_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_500 ~v0 v1 v2 v3 = du_walk3_500 v1 v2 v3
du_walk3_500 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_500 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v3 v4
        -> coe
             du_walkI_490 (coe v3) (coe du_walk3_500 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_460 (coe v0) (coe v1) (coe v3) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_268
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_268
                   (coe du_jlive_460 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_460 (coe v0) (coe v1) (coe v6) (coe v7))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Walk.walk
d_walk_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_522 ~v0 v1 v2 v3 = du_walk_522 v1 v2 v3
du_walk_522 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_522 v0 v1 v2
  = coe du_liveOf_530 (coe du_walk3_500 (coe v0) (coe v1) (coe v2))
-- Once.LinCore.VAlloc.Walk._.liveOf
d_liveOf_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_530 ~v0 ~v1 ~v2 ~v3 v4 = du_liveOf_530 v4
du_liveOf_530 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_530 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Walk.cross
d_cross_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
d_cross_536 ~v0 v1 v2 v3 = du_cross_536 v1 v2 v3
du_cross_536 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
du_cross_536 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_walk3_500 (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VAlloc.blockAt
d_blockAt_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150
d_blockAt_540 ~v0 v1 v2 = du_blockAt_540 v1 v2
du_blockAt_540 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150
du_blockAt_540 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_540 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.lookupL
d_lookupL_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_554 ~v0 v1 v2 = du_lookupL_554 v1 v2
du_lookupL_554 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_554 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_554 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.paramsOf
d_paramsOf_568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [Integer]
d_paramsOf_568 ~v0 v1 v2 = du_paramsOf_568 v1 v2
du_paramsOf_568 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [Integer]
du_paramsOf_568 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 -> MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_540 (coe v0) (coe v1))
-- Once.LinCore.VAlloc.liveIns
d_liveIns_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_574 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_610 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_522 (coe du_lookupL_554 (coe v3))
                              (coe du_paramsOf_568 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VAlloc._.eqN
d_eqN_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [[Integer]] -> [Integer] -> [Integer] -> Bool
d_eqN_590 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_eqN_590 v4 v5
du_eqN_590 :: [Integer] -> [Integer] -> Bool
du_eqN_590 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_590 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc._.eqL
d_eqL_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]] -> Bool
d_eqL_600 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_eqL_600 v4 v5
du_eqL_600 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_600 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_eqN_590 (coe v2) (coe v4))
                    (coe du_eqL_600 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc._.nextOr
d_nextOr_610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_610 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_610 v0 v4 v5 v6 v7
du_nextOr_610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_610 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_600 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_574 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VAlloc.copyPair
d_copyPair_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_622 ~v0 v1 = du_copyPair_622 v1
du_copyPair_622 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_622 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VAlloc.zipP
d_zipP_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_630 ~v0 v1 v2 = du_zipP_630 v1 v2
du_zipP_630 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_630 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_630 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.movesC
d_movesC_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_646 ~v0 v1 v2 = du_movesC_646 v1 v2
du_movesC_646 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_646 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_622 (coe v2))
             (coe du_movesC_646 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v2 v3
        -> coe du_zipP_630 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_630 (coe v4) (coe v0 v3))
             (coe du_zipP_630 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.namesC
d_namesC_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
d_namesC_678 ~v0 v1 = du_namesC_678 v1
du_namesC_678 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 -> [Integer]
du_namesC_678 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v1 v2
        -> coe
             du_unionN_268 (coe du_useI_286 (coe v1))
             (coe
                du_unionN_268 (coe du_defI_288 (coe v1))
                (coe du_namesC_678 (coe v2)))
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
-- Once.LinCore.VAlloc.Graph
d_Graph_700 a0 = ()
data T_Graph_700
  = C_graph_718 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] [Integer]
-- Once.LinCore.VAlloc.Graph.names
d_names_710 :: T_Graph_700 -> [Integer]
d_names_710 v0
  = case coe v0 of
      C_graph_718 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph.confl
d_confl_712 ::
  T_Graph_700 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_712 v0
  = case coe v0 of
      C_graph_718 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph.moves
d_moves_714 ::
  T_Graph_700 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_714 v0
  = case coe v0 of
      C_graph_718 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph.cross
d_cross_716 :: T_Graph_700 -> [Integer]
d_cross_716 v0
  = case coe v0 of
      C_graph_718 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.blkG
d_blkG_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_720 ~v0 v1 v2 v3 v4 = du_blkG_720 v1 v2 v3 v4
du_blkG_720 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_720 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_742 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_522 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v4)))
             (coe
                du_blkG_720 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc._.blkStep
d_blkStep_742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_742 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_742 v6 v7 v8 v9 v10 v11
du_blkStep_742 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_742 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_444
                                 (coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_444
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v3))
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_646 (coe v1)
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_268
                                 (coe MAlonzo.Code.Once.LinCore.VCode.d_params_158 (coe v3))
                                 (coe
                                    du_unionN_268
                                    (coe
                                       du_namesC_678
                                       (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.livesF
d_livesF_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> [[Integer]]
d_livesF_760 v0 v1
  = coe
      d_liveIns_574 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v1)))
-- Once.LinCore.VAlloc.graphOf
d_graphOf_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 -> T_Graph_700
d_graphOf_768 v0 v1
  = coe du_graphL_806 (coe v1) (coe d_livesF_760 (coe v0) (coe v1))
-- Once.LinCore.VAlloc._.graphW
d_graphW_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_700
d_graphW_776 ~v0 ~v1 v2 v3 v4 v5 v6 = du_graphW_776 v2 v3 v4 v5 v6
du_graphW_776 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_700
du_graphW_776 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           C_graph_718
                           (coe
                              du_unionN_268
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0))
                              (coe
                                 du_unionN_268
                                 (coe
                                    du_namesC_678
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))
                                 (coe v10)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_444
                                 (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0))
                                 (coe v5))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_444
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0))
                                    (coe MAlonzo.Code.Once.LinCore.VCode.d_params_184 (coe v0)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6)
                                    (coe v7))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_646 (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))
                              (coe v9))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v11 ->
                                    coe
                                      du_unionN_268
                                      (coe
                                         du_cross_536 (coe v1) (coe v2)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v11)))))
                              (coe
                                 du_cross_536 (coe v1) (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc._.graphP
d_graphP_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_700
d_graphP_798 ~v0 ~v1 v2 v3 v4 = du_graphP_798 v2 v3 v4
du_graphP_798 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_700
du_graphP_798 v0 v1 v2
  = coe
      du_graphW_776 (coe v0) (coe v1) (coe v2)
      (coe
         du_walk_522 (coe v1) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_186 (coe v0)))
      (coe
         du_blkG_720 (coe v1) (coe v2) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0)))
-- Once.LinCore.VAlloc._.graphL
d_graphL_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [[Integer]] -> T_Graph_700
d_graphL_806 ~v0 ~v1 v2 v3 = du_graphL_806 v2 v3
du_graphL_806 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [[Integer]] -> T_Graph_700
du_graphL_806 v0 v1
  = coe
      du_graphP_798 (coe v0) (coe du_lookupL_554 (coe v1))
      (coe
         du_paramsOf_568
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v0)))
-- Once.LinCore.VAlloc.Col
d_Col_812 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_812 = erased
-- Once.LinCore.VAlloc.colOf
d_colOf_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_814 ~v0 v1 v2 = du_colOf_814 v1 v2
du_colOf_814 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_814 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_814 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.ends
d_ends_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_826 ~v0 v1 v2 = du_ends_826 v1 v2
du_ends_826 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_826 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe v1))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
              (coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe
                    eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe v1))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VAlloc.colours
d_colours_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_834 ~v0 v1 v2 = du_colours_834 v1 v2
du_colours_834 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_834 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_834 (coe v0) (coe v3)))
             (coe du_colours_834 (coe v0) (coe v3))
             (coe du_colOf_814 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.leastFree
d_leastFree_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_846 ~v0 v1 = du_leastFree_846 v1
du_leastFree_846 :: [Integer] -> Integer
du_leastFree_846 v0
  = coe
      du_go_854 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VAlloc._.go
d_go_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_854 ~v0 v1 v2 v3 = du_go_854 v1 v2 v3
du_go_854 :: [Integer] -> Integer -> Integer -> Integer
du_go_854 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_262 v1 v0)
                (coe
                   du_go_854 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VAlloc.pick
d_pick_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer
d_pick_862 ~v0 v1 v2 = du_pick_862 v1 v2
du_pick_862 :: [Integer] -> [Integer] -> Integer
du_pick_862 v0 v1
  = case coe v1 of
      [] -> coe du_leastFree_846 (coe v0)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_262 v2 v0) (coe du_pick_862 (coe v0) (coe v3))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.colourAll
d_colourAll_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  T_Graph_700 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_872 ~v0 v1 v2 v3 v4 = du_colourAll_872 v1 v2 v3 v4
du_colourAll_872 ::
  Integer ->
  T_Graph_700 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_872 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_colourAll_872 (coe v0) (coe v1) (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                   (coe
                      du_pick_862
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_834 (coe v3)
                            (coe du_ends_826 (coe d_confl_712 (coe v1)) (coe v4)))
                         (coe
                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                            (coe du_memN_262 v4 (d_cross_716 (coe v1)))
                            (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                      (coe
                         du_colours_834 (coe v3)
                         (coe du_ends_826 (coe d_moves_714 (coe v1)) (coe v4)))))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.backE
d_backE_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_894 ~v0 v1 v2 v3 v4 = du_backE_894 v1 v2 v3 v4
du_backE_894 ::
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_894 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0 v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VAlloc.cat2
d_cat2_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_904 ~v0 v1 v2 = du_cat2_904 v1 v2
du_cat2_904 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_904 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.backC
d_backC_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_914 ~v0 v1 v2 v3 = du_backC_914 v1 v2 v3
du_backC_914 ::
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_126 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_914 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__130 v3 v4
        -> coe du_backC_914 (coe v0) (coe v1) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_134 v3 v4
        -> coe du_backE_894 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_142 v3 v4 v5 v6 v7
        -> coe
             du_cat2_904 (coe du_backE_894 (coe v0) (coe v1) (coe v4) (coe v5))
             (coe du_backE_894 (coe v0) (coe v1) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_144 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_146
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.backF
d_backF_956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_956 ~v0 v1 v2 v3 = du_backF_956 v1 v2 v3
du_backF_956 ::
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_150] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_956 v0 v1 v2
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v2)
      (:) v3 v4
        -> coe
             du_cat2_904
             (coe
                du_backC_914 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.d_body_160 (coe v3)))
             (coe
                du_backF_956 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.backFirst
d_backFirst_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_970 ~v0 v1 v2 = du_backFirst_970 v1 v2
du_backFirst_970 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_970 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_262 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_262 v4 v2))
                        (coe du_memN_262 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_262 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_262 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.allocF
d_allocF_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_984 v0 v1 v2
  = coe
      du_allocG_1006 (coe v1)
      (coe
         du_backF_956
         (coe
            du_paramsOf_568
            (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v2)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_188 (coe v2)))
      (coe d_graphOf_768 (coe v0) (coe v2))
-- Once.LinCore.VAlloc._.allocC
d_allocC_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_994 ~v0 ~v1 ~v2 v3 = du_allocC_994 v3
du_allocC_994 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_994 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_814 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VAlloc._.allocG
d_allocG_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_700 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1006 ~v0 v1 ~v2 v3 v4 = du_allocG_1006 v1 v3 v4
du_allocG_1006 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_700 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1006 v0 v1 v2
  = coe
      du_allocC_994
      (coe
         du_colourAll_872 (coe v0) (coe v2)
         (coe du_backFirst_970 (coe v1) (coe d_names_710 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
