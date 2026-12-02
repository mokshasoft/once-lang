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
d_body_202 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_body_202 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v0)
-- Once.LinCore.VAlloc._.VBlock.params
d_params_204 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 -> [AgdaAny]
d_params_204 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v0)
-- Once.LinCore.VAlloc._.VFun.blocks
d_blocks_220 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_blocks_220 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VAlloc._.VFun.entry
d_entry_222 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_entry_222 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)
-- Once.LinCore.VAlloc._.VFun.frame
d_frame_224 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frame_224 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_174 (coe v0)
-- Once.LinCore.VAlloc._.VFun.name
d_name_226 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v0)
-- Once.LinCore.VAlloc._.VFun.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)
-- Once.LinCore.VAlloc.memN
d_memN_258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_258 ~v0 v1 = du_memN_258 v1
du_memN_258 :: Integer -> [Integer] -> Bool
du_memN_258 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VAlloc.unionN
d_unionN_264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_264 ~v0 v1 v2 = du_unionN_264 v1 v2
du_unionN_264 :: [Integer] -> [Integer] -> [Integer]
du_unionN_264 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_258 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VAlloc.minusN
d_minusN_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_274 ~v0 v1 v2 = du_minusN_274 v1 v2
du_minusN_274 :: [Integer] -> [Integer] -> [Integer]
du_minusN_274 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_258 v2 v1))
      v0
-- Once.LinCore.VAlloc.useI
d_useI_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_useI_282 ~v0 v1 = du_useI_282 v1
du_useI_282 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_useI_282 v0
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
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.defI
d_defI_284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_defI_284 ~v0 v1 = du_defI_284 v1
du_defI_284 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_defI_284 v0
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
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.copyOf
d_copyOf_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
d_copyOf_418 ~v0 v1 = du_copyOf_418 v1
du_copyOf_418 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 -> [Integer]
du_copyOf_418 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.C_vmov_32 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VAlloc.Edges
d_Edges_426 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_426 = erased
-- Once.LinCore.VAlloc.pairs
d_pairs_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_428 ~v0 v1 v2 = du_pairs_428 v1 v2
du_pairs_428 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_428 v0 v1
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
d_jlive_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_444 ~v0 v1 v2 v3 v4 = du_jlive_444 v1 v2 v3 v4
du_jlive_444 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_444 v0 v1 v2 v3
  = coe
      du_unionN_264 (coe v3) (coe du_minusN_274 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VAlloc.Walk.walk
d_walk_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_450 ~v0 v1 v2 v3 = du_walk_450 v1 v2 v3
du_walk_450 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_450 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_264 (coe du_useI_282 (coe v3))
                (coe
                   du_minusN_274
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe du_walk_450 (coe v0) (coe v1) (coe v4)))
                   (coe du_defI_284 (coe v3))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_pairs_428 (coe du_defI_284 (coe v3))
                   (coe
                      du_minusN_274
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe du_walk_450 (coe v0) (coe v1) (coe v4)))
                      (coe du_copyOf_418 (coe v3))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_pairs_428 (coe du_defI_284 (coe v3)) (coe du_defI_284 (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe du_walk_450 (coe v0) (coe v1) (coe v4)))))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_444 (coe v0) (coe v1) (coe v3) (coe v4))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_264
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_264
                   (coe du_jlive_444 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_444 (coe v0) (coe v1) (coe v6) (coe v7))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.blockAt
d_blockAt_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142
d_blockAt_476 ~v0 v1 v2 = du_blockAt_476 v1 v2
du_blockAt_476 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142
du_blockAt_476 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_476 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.lookupL
d_lookupL_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_490 ~v0 v1 v2 = du_lookupL_490 v1 v2
du_lookupL_490 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_490 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_490 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.paramsOf
d_paramsOf_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
d_paramsOf_504 ~v0 v1 v2 = du_paramsOf_504 v1 v2
du_paramsOf_504 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [Integer]
du_paramsOf_504 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 -> MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_476 (coe v0) (coe v1))
-- Once.LinCore.VAlloc.liveIns
d_liveIns_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_510 ~v0 v1 v2 v3 = du_liveIns_510 v1 v2 v3
du_liveIns_510 ::
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  Integer -> [[Integer]] -> [[Integer]]
du_liveIns_510 v0 v1 v2
  = case coe v1 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                du_liveIns_510 (coe v0) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v4 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_450 (coe du_lookupL_490 (coe v2))
                              (coe du_paramsOf_504 (coe v0))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4)))))
                   (coe v0)))
-- Once.LinCore.VAlloc.copyPair
d_copyPair_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_524 ~v0 v1 = du_copyPair_524 v1
du_copyPair_524 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VIns_24 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_524 v0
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
d_zipP_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_532 ~v0 v1 v2 = du_zipP_532 v1 v2
du_zipP_532 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_532 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_532 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.movesC
d_movesC_548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_548 ~v0 v1 v2 = du_movesC_548 v1 v2
du_movesC_548 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_548 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_524 (coe v2))
             (coe du_movesC_548 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v2 v3
        -> coe du_zipP_532 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_532 (coe v4) (coe v0 v3))
             (coe du_zipP_532 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.namesC
d_namesC_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 -> [Integer]
d_namesC_580 ~v0 v1 = du_namesC_580 v1
du_namesC_580 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 -> [Integer]
du_namesC_580 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v1 v2
        -> coe
             du_unionN_264 (coe du_useI_282 (coe v1))
             (coe
                du_unionN_264 (coe du_defI_284 (coe v1))
                (coe du_namesC_580 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph
d_Graph_602 a0 = ()
data T_Graph_602
  = C_graph_616 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.LinCore.VAlloc.Graph.names
d_names_610 :: T_Graph_602 -> [Integer]
d_names_610 v0
  = case coe v0 of
      C_graph_616 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph.confl
d_confl_612 ::
  T_Graph_602 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_612 v0
  = case coe v0 of
      C_graph_616 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.Graph.moves
d_moves_614 ::
  T_Graph_602 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_614 v0
  = case coe v0 of
      C_graph_616 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.blkG
d_blkG_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_618 ~v0 v1 v2 v3 v4 = du_blkG_618 v1 v2 v3 v4
du_blkG_618 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_618 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_pairs_428
                   (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v4))
                   (coe v0 v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_walk_450 (coe v0) (coe v1)
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4))))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_blkG_618 (coe v0) (coe v1)
                         (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_movesC_548 (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_blkG_618 (coe v0) (coe v1)
                            (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))))
                (coe
                   du_unionN_264
                   (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v4))
                   (coe
                      du_unionN_264
                      (coe
                         du_namesC_580
                         (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4)))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               du_blkG_618 (coe v0) (coe v1)
                               (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.graphOf
d_graphOf_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> T_Graph_602
d_graphOf_640 ~v0 v1 = du_graphOf_640 v1
du_graphOf_640 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> T_Graph_602
du_graphOf_640 v0
  = coe
      C_graph_616
      (coe
         du_unionN_264
         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0))
         (coe
            du_unionN_264
            (coe
               du_namesC_580
               (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     du_blkG_618
                     (coe
                        du_lookupL_490
                        (coe
                           du_liveIns_510
                           (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
                           (coe
                              addInt
                              (coe
                                 addInt (coe (2 :: Integer))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_length_268
                                    (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_length_268
                                 (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))
                     (coe
                        du_paramsOf_504
                        (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_pairs_428
            (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  du_walk_450
                  (coe
                     du_lookupL_490
                     (coe
                        du_liveIns_510
                        (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
                        (coe
                           addInt
                           (coe
                              addInt (coe (2 :: Integer))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_length_268
                                 (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_map_22
                           (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))
                  (coe
                     du_paramsOf_504
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_pairs_428
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0))
               (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     du_walk_450
                     (coe
                        du_lookupL_490
                        (coe
                           du_liveIns_510
                           (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
                           (coe
                              addInt
                              (coe
                                 addInt (coe (2 :: Integer))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_length_268
                                    (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_length_268
                                 (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))
                     (coe
                        du_paramsOf_504
                        (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0))))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     du_blkG_618
                     (coe
                        du_lookupL_490
                        (coe
                           du_liveIns_510
                           (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
                           (coe
                              addInt
                              (coe
                                 addInt (coe (2 :: Integer))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_length_268
                                    (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_length_268
                                 (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                              (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))
                     (coe
                        du_paramsOf_504
                        (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_movesC_548
            (coe
               du_paramsOf_504
               (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
            (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  du_blkG_618
                  (coe
                     du_lookupL_490
                     (coe
                        du_liveIns_510
                        (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))
                        (coe
                           addInt
                           (coe
                              addInt (coe (2 :: Integer))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_length_268
                                 (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_map_22
                           (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))))
                  (coe
                     du_paramsOf_504
                     (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
                  (coe (0 :: Integer))
                  (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0))))))
-- Once.LinCore.VAlloc.Col
d_Col_658 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_658 = erased
-- Once.LinCore.VAlloc.colOf
d_colOf_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_660 ~v0 v1 v2 = du_colOf_660 v1 v2
du_colOf_660 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_660 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_660 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.ends
d_ends_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_672 ~v0 v1 v2 = du_ends_672 v1 v2
du_ends_672 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_672 v0 v1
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
d_colours_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_680 ~v0 v1 v2 = du_colours_680 v1 v2
du_colours_680 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_680 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_680 (coe v0) (coe v3)))
             (coe du_colours_680 (coe v0) (coe v3))
             (coe du_colOf_660 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.leastFree
d_leastFree_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_692 ~v0 v1 = du_leastFree_692 v1
du_leastFree_692 :: [Integer] -> Integer
du_leastFree_692 v0
  = coe
      du_go_700 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VAlloc._.go
d_go_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_700 ~v0 v1 v2 v3 = du_go_700 v1 v2 v3
du_go_700 :: [Integer] -> Integer -> Integer -> Integer
du_go_700 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_258 v1 v0)
                (coe
                   du_go_700 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VAlloc.pick
d_pick_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer
d_pick_708 ~v0 v1 v2 = du_pick_708 v1 v2
du_pick_708 :: [Integer] -> [Integer] -> Integer
du_pick_708 v0 v1
  = case coe v1 of
      [] -> coe du_leastFree_692 (coe v0)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_258 v2 v0) (coe du_pick_708 (coe v0) (coe v3))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.colourAll
d_colourAll_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Graph_602 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_718 ~v0 v1 v2 v3 = du_colourAll_718 v1 v2 v3
du_colourAll_718 ::
  T_Graph_602 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_718 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_colourAll_718 (coe v0) (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                   (coe
                      du_pick_708
                      (coe
                         du_colours_680 (coe v2)
                         (coe du_ends_672 (coe d_confl_612 (coe v0)) (coe v3)))
                      (coe
                         du_colours_680 (coe v2)
                         (coe du_ends_672 (coe d_moves_614 (coe v0)) (coe v3)))))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VAlloc.allocF
d_allocF_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_736 ~v0 v1 = du_allocF_736 v1
du_allocF_736 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocF_736 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer)
              (coe
                 du_colOf_660
                 (coe
                    du_colourAll_718 (coe du_graphOf_640 (coe v0))
                    (coe d_names_610 (coe du_graphOf_640 (coe v0)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer))
         (coe
            du_colourAll_718 (coe du_graphOf_640 (coe v0))
            (coe d_names_610 (coe du_graphOf_640 (coe v0)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
