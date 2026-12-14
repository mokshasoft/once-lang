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

module MAlonzo.Code.Once.LinCore.CoreOpt.Normalise where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Normalise._._∋[_]_
d__'8715''91'_'93'__12 a0 a1 a2 a3 = ()
-- Once.LinCore.CoreOpt.Normalise._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.Normalise._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.Normalise._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.CoreOpt.Normalise._.LTm
d_LTm_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_74 = erased
-- Once.LinCore.CoreOpt.Normalise._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.Normalise._.Look
d_Look_80 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.CoreOpt.Normalise._.Sg
d_Sg_98 a0 = ()
-- Once.LinCore.CoreOpt.Normalise._.Sig
d_Sig_102 a0 = ()
-- Once.LinCore.CoreOpt.Normalise._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Normalise._.Sg.cod
d_cod_672 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sg.dom
d_dom_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sg.env
d_env_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sg.gr
d_gr_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sg.kd
d_kd_680 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_680 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sig.info
d_info_684 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_684 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sig.sA
d_sA_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Normalise._.Sig.sB
d_sB_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Normalise.SV
d_SV_774 a0 = ()
data T_SV_774
  = C_sv'45'unit_776 | C_sv'45'pair_778 T_SV_774 T_SV_774 |
    C_sv'45'inl_780 T_SV_774 | C_sv'45'inr_782 T_SV_774 |
    C_sv'45'var_784 Integer |
    C_sv'45'lit_788 MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
                    AgdaAny |
    C_sv'45'op_790 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
                   T_SV_774 |
    C_sv'45'lam1_800 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 T_SV_774 |
    C_sv'45'lamω_810 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                     MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 T_SV_774 |
    C_sv'45'lamω'7580'_820 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                           MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                           MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                           MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                           MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                           MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 T_SV_774 |
    C_sv'45'ct_822 T_SV_774 | C_sv'45'in_824 T_SV_774 |
    C_sv'45'cond_826 T_SV_774 T_SV_774 T_SV_774
-- Once.LinCore.CoreOpt.Normalise.distV
d_distV_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_SV_774 -> T_SV_774 -> Maybe T_SV_774
d_distV_828 ~v0 v1 v2 = du_distV_828 v1 v2
du_distV_828 :: T_SV_774 -> T_SV_774 -> Maybe T_SV_774
du_distV_828 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         C_sv'45'inl_780 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_sv'45'inl_780 (coe C_sv'45'pair_778 (coe v0) (coe v3)))
         C_sv'45'inr_782 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_sv'45'inr_782 (coe C_sv'45'pair_778 (coe v0) (coe v3)))
         C_sv'45'cond_826 v3 v4 v5
           -> coe
                du_distM_830 (coe v3) (coe du_distV_828 (coe v0) (coe v4))
                (coe du_distV_828 (coe v0) (coe v5))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Normalise.distM
d_distM_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_SV_774 -> Maybe T_SV_774 -> Maybe T_SV_774 -> Maybe T_SV_774
d_distM_830 ~v0 v1 v2 v3 = du_distM_830 v1 v2 v3
du_distM_830 ::
  T_SV_774 -> Maybe T_SV_774 -> Maybe T_SV_774 -> Maybe T_SV_774
du_distM_830 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v2 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'cond_826 (coe v0) (coe v4) (coe v5))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Normalise.hidden
d_hidden_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> T_SV_774
d_hidden_864 ~v0 = du_hidden_864
du_hidden_864 :: T_SV_774
du_hidden_864 = coe C_sv'45'var_784 (coe (2000 :: Integer))
-- Once.LinCore.CoreOpt.Normalise.envOf
d_envOf_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_SV_774
d_envOf_866 ~v0 v1 = du_envOf_866 v1
du_envOf_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_SV_774
du_envOf_866 v0
  = let v1 = coe C_sv'45'var_784 (coe (1000 :: Integer)) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe C_sv'45'unit_776
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                C_sv'45'pair_778 (coe du_envOf_866 (coe v2))
                (coe du_envOf_866 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Normalise.internalSem
d_internalSem_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_internalSem_876 ~v0 ~v1 ~v2 v3 = du_internalSem_876 v3
du_internalSem_876 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_internalSem_876 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.SigOp.Info.C_primV_96 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Normalise.pureSig
d_pureSig_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureSig_878 ~v0 v1 = du_pureSig_878 v1
du_pureSig_878 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureSig_878 v0
  = coe
      du_internalSem_876
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.CoreOpt.Normalise.Found
d_Found_892 a0 a1 a2 a3 a4 a5 = ()
data T_Found_892
  = C_found_910 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Look_2588
-- Once.LinCore.CoreOpt.Normalise.findBody
d_findBody_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  T_Found_892
d_findBody_922 ~v0 v1 ~v2 ~v3 v4 v5 = du_findBody_922 v1 v4 v5
du_findBody_922 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  T_Found_892
du_findBody_922 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_here_746
                      -> coe
                           C_found_910 (coe v7) (coe v5) (coe v6)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lk'45'here_2598)
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_there_756 v13
                      -> coe
                           du_deeper_936 (coe du_findBody_922 (coe v7) (coe v5) (coe v13))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Normalise._.deeper
d_deeper_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  T_Found_892 -> T_Found_892
d_deeper_936 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_deeper_936 v8
du_deeper_936 :: T_Found_892 -> T_Found_892
du_deeper_936 v0
  = case coe v0 of
      C_found_910 v1 v2 v3 v4
        -> coe
             C_found_910 (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lk'45'there_2620 v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Normalise.Fuelled
d_Fuelled_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> () -> ()
d_Fuelled_942 = erased
-- Once.LinCore.CoreOpt.Normalise.unread
d_unread_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_unread_948 ~v0 ~v1 ~v2 = du_unread_948
du_unread_948 :: Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_unread_948 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Normalise.give
d_give_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  AgdaAny -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_give_952 ~v0 ~v1 v2 v3 = du_give_952 v2 v3
du_give_952 ::
  AgdaAny -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_give_952 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v0))
-- Once.LinCore.CoreOpt.Normalise.bindF
d_bindF_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (AgdaAny ->
   Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bindF_962 ~v0 ~v1 ~v2 v3 v4 v5 = du_bindF_962 v3 v4 v5
du_bindF_962 ::
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (AgdaAny ->
   Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bindF_962 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v0 v2)
      (coe
         (\ v3 ->
            coe
              v1 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
              (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))))
-- Once.LinCore.CoreOpt.Normalise.maybeF
d_maybeF_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  Maybe AgdaAny ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_maybeF_974 ~v0 ~v1 v2 = du_maybeF_974 v2
du_maybeF_974 ::
  Maybe AgdaAny ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_maybeF_974 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe du_give_952 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe (\ v1 -> coe du_unread_948)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Normalise.tick
d_tick_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tick_980 ~v0 ~v1 v2 v3 = du_tick_980 v2 v3
du_tick_980 ::
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_tick_980 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe (coe v0 v2)
-- Once.LinCore.CoreOpt.Normalise.nf
d_nf_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_nf_996 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v1 of
      0 -> coe (\ v10 -> coe du_unread_948)
      _ -> let v10 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                du_tick_980
                (coe
                   d_stepC_1006 (coe v0) (coe v10) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9)))
-- Once.LinCore.CoreOpt.Normalise.stepC
d_stepC_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepC_1006 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10
          = d_step_1016
              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
              (coe v7) (coe v8) (coe v9) in
    coe
      (case coe v9 of
         C_sv'45'cond_826 v11 v12 v13
           -> coe
                du_bindF_962
                (coe
                   d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v12))
                (coe
                   (\ v14 ->
                      coe
                        du_bindF_962
                        (coe
                           d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v13))
                        (coe
                           (\ v15 ->
                              coe
                                du_give_952
                                (coe C_sv'45'cond_826 (coe v11) (coe v14) (coe v15))))))
         _ -> coe v10)
-- Once.LinCore.CoreOpt.Normalise.step
d_step_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_1016 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = \ v10 -> coe du_unread_948 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe du_give_952 (coe v9)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
           -> coe
                du_bindF_962
                (coe
                   d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v12)
                   (coe v6) (coe v16) (coe v8) (coe v9))
                (coe
                   d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v12) (coe v5)
                   (coe v6) (coe v15) (coe v8))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v16 v17
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                         -> case coe v9 of
                              C_sv'45'pair_778 v22 v23
                                -> coe
                                     du_bindF_962
                                     (coe
                                        d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v18)
                                        (coe v20) (coe v6) (coe v16) (coe v8) (coe v22))
                                     (coe
                                        (\ v24 ->
                                           coe
                                             du_bindF_962
                                             (coe
                                                d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v19) (coe v21) (coe v6) (coe v17) (coe v8)
                                                (coe v23))
                                             (coe
                                                (\ v25 ->
                                                   coe
                                                     du_give_952
                                                     (coe C_sv'45'pair_778 (coe v24) (coe v25))))))
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> case coe v9 of
                C_sv'45'pair_778 v13 v14 -> coe du_give_952 (coe v13)
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> coe
                       du_give_952 (coe C_sv'45'pair_778 (coe v9) (coe C_sv'45'unit_776))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> case coe v9 of
                C_sv'45'pair_778 v13 v14 -> coe du_give_952 (coe v14)
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> coe
                       du_give_952 (coe C_sv'45'pair_778 (coe C_sv'45'unit_776) (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v20 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                       -> case coe v9 of
                                            C_sv'45'pair_778 v23 v24
                                              -> case coe v23 of
                                                   C_sv'45'pair_778 v25 v26
                                                     -> coe
                                                          du_give_952
                                                          (coe
                                                             C_sv'45'pair_778 (coe v25)
                                                             (coe
                                                                C_sv'45'pair_778 (coe v26)
                                                                (coe v24)))
                                                   _ -> coe v10
                                            _ -> coe v10
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v16 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                       -> case coe v9 of
                                            C_sv'45'pair_778 v23 v24
                                              -> case coe v24 of
                                                   C_sv'45'pair_778 v25 v26
                                                     -> coe
                                                          du_give_952
                                                          (coe
                                                             C_sv'45'pair_778
                                                             (coe
                                                                C_sv'45'pair_778 (coe v23)
                                                                (coe v25))
                                                             (coe v26))
                                                   _ -> coe v10
                                            _ -> coe v10
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> case coe v9 of
                              C_sv'45'pair_778 v18 v19
                                -> coe du_give_952 (coe C_sv'45'pair_778 (coe v19) (coe v18))
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> coe du_give_952 (coe C_sv'45'pair_778 (coe v9) (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe du_give_952 (coe C_sv'45'unit_776)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                  -> coe du_give_952 (coe C_sv'45'inl_780 (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                  -> coe du_give_952 (coe C_sv'45'inr_782 (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v15 v16
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v17 v18
                  -> case coe v9 of
                       C_sv'45'inl_780 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17) (coe v5)
                              (coe v6) (coe v15) (coe v8) (coe v19)
                       C_sv'45'inr_782 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v18) (coe v5)
                              (coe v6) (coe v16) (coe v8) (coe v19)
                       C_sv'45'op_790 v19 v20
                         -> coe
                              du_bindF_962
                              (coe
                                 d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17) (coe v5)
                                 (coe v6) (coe v15) (coe v8) (coe du_hidden_864))
                              (coe
                                 (\ v21 ->
                                    coe
                                      du_bindF_962
                                      (coe
                                         d_nf_996 (coe v0) (coe v1) (coe v2) (coe v3) (coe v18)
                                         (coe v5) (coe v6) (coe v16) (coe v8) (coe du_hidden_864))
                                      (coe
                                         (\ v22 ->
                                            coe
                                              du_give_952
                                              (coe
                                                 C_sv'45'cond_826 (coe v9) (coe v21) (coe v22))))))
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v16 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v17 v18
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                       -> case coe v20 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                                              -> case coe v9 of
                                                   C_sv'45'pair_778 v25 v26
                                                     -> case coe v26 of
                                                          C_sv'45'inl_780 v27
                                                            -> coe
                                                                 du_give_952
                                                                 (coe
                                                                    C_sv'45'inl_780
                                                                    (coe
                                                                       C_sv'45'pair_778 (coe v25)
                                                                       (coe v27)))
                                                          C_sv'45'inr_782 v27
                                                            -> coe
                                                                 du_give_952
                                                                 (coe
                                                                    C_sv'45'inr_782
                                                                    (coe
                                                                       C_sv'45'pair_778 (coe v25)
                                                                       (coe v27)))
                                                          C_sv'45'op_790 v27 v28
                                                            -> coe
                                                                 du_give_952
                                                                 (coe
                                                                    C_sv'45'cond_826 (coe v26)
                                                                    (coe
                                                                       C_sv'45'inl_780
                                                                       (coe
                                                                          C_sv'45'pair_778 (coe v25)
                                                                          (coe du_hidden_864)))
                                                                    (coe
                                                                       C_sv'45'inr_782
                                                                       (coe
                                                                          C_sv'45'pair_778 (coe v25)
                                                                          (coe du_hidden_864))))
                                                          C_sv'45'cond_826 v27 v28 v29
                                                            -> coe
                                                                 du_maybeF_974
                                                                 (coe
                                                                    du_distV_828 (coe v25)
                                                                    (coe v26))
                                                          _ -> coe v10
                                                   _ -> coe v10
                                            _ -> coe v10
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                  -> coe du_give_952 (coe C_sv'45'in_824 (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v11 v12 v13 v14 v15 v16 v17 v19
           -> case coe v11 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                  -> coe du_give_952 (coe C_sv'45'ct_822 (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v12 v17
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                  -> case coe v18 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v20 v21
                         -> case coe v9 of
                              C_sv'45'pair_778 v22 v23
                                -> case coe v22 of
                                     C_sv'45'ct_822 v24
                                       -> coe
                                            du_label1_1034 (coe v0) (coe v1) (coe v21) (coe v19)
                                            (coe v5)
                                            (coe du_findBody_922 (coe v2) (coe v6) (coe v17))
                                            (coe v24) (coe v23)
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v15
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                         -> case coe v9 of
                              C_sv'45'pair_778 v20 v21
                                -> coe
                                     du_bindF_962
                                     (coe
                                        d_nf_996 (coe v0) (coe v1) (coe v2)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                           (coe v3) (coe v16))
                                        (coe v17) (coe v19) (coe v6) (coe v15)
                                        (coe C_sv'45'pair_778 (coe v8) (coe v20)) (coe v21))
                                     (coe
                                        (\ v22 ->
                                           coe
                                             du_give_952
                                             (coe C_sv'45'pair_778 (coe v20) (coe v22))))
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
           -> coe
                d_nf_996 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)
                (coe v5) (coe v6) (coe v14) (coe C_sv'45'unit_776) (coe v9)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v15
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v8 of
                       C_sv'45'pair_778 v18 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v16) (coe v4) (coe v5)
                              (coe v6) (coe v15) (coe v18) (coe v9)
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v15
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v8 of
                       C_sv'45'pair_778 v18 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v17) (coe v4) (coe v5)
                              (coe v6) (coe v15) (coe v19) (coe v9)
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v15 v16
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v17 v18
                  -> case coe v8 of
                       C_sv'45'inl_780 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v17) (coe v4) (coe v5)
                              (coe v6) (coe v15) (coe v19) (coe v9)
                       C_sv'45'inr_782 v19
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v2) (coe v18) (coe v4) (coe v5)
                              (coe v6) (coe v16) (coe v19) (coe v9)
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
           -> coe du_give_952 (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v12 v16
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v17 v18
                  -> case coe v8 of
                       C_sv'45'ct_822 v19
                         -> coe
                              du_labelω_1052 (coe v0) (coe v1) (coe v18) (coe v4) (coe v5)
                              (coe du_findBody_922 (coe v2) (coe v6) (coe v16)) (coe v19)
                              (coe v9)
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v16 v17
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
                  -> coe
                       du_give_952
                       (coe
                          C_sv'45'lam1_800 (coe v2) (coe v4) (coe v20) (coe v21) (coe v6)
                          (coe v16) (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v16 v17
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
                  -> coe
                       du_give_952
                       (coe
                          C_sv'45'lamω_810 (coe v2) (coe v4) (coe v20) (coe v21) (coe v6)
                          (coe v16) (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                         -> case coe v9 of
                              C_sv'45'pair_778 v21 v22
                                -> case coe v21 of
                                     C_sv'45'lam1_800 v23 v24 v25 v26 v27 v28 v29
                                       -> coe
                                            d_nf_996 (coe v0) (coe v1) (coe v23)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v24) (coe v25))
                                            (coe v26) (coe v27) (coe v28) (coe C_sv'45'unit_776)
                                            (coe C_sv'45'pair_778 (coe v29) (coe v22))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
                  -> case coe v8 of
                       C_sv'45'lamω_810 v18 v19 v20 v21 v22 v23 v24
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v18) (coe v19) (coe v20) (coe v21)
                              (coe v22) (coe v23) (coe v24) (coe v9)
                       C_sv'45'lamω'7580'_820 v18 v19 v20 v21 v22 v23 v24
                         -> coe
                              d_nf_996 (coe v0) (coe v1) (coe v18) (coe v19) (coe v20) (coe v21)
                              (coe v22)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v19)
                                    (coe v20))
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v23)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                       (coe v20))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
                              (coe v24) (coe v9)
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v16 v17
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
                  -> coe
                       du_give_952
                       (coe
                          C_sv'45'lamω'7580'_820 (coe v2) (coe v4) (coe v20) (coe v21)
                          (coe v6) (coe v16) (coe v9))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                         -> case coe v9 of
                              C_sv'45'pair_778 v21 v22
                                -> case coe v21 of
                                     C_sv'45'lamω_810 v23 v24 v25 v26 v27 v28 v29
                                       -> coe
                                            d_nf_996 (coe v0) (coe v1) (coe v23)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v24) (coe v25))
                                            (coe v26) (coe v27)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownω_2482
                                               (coe v0) (coe v23) (coe v24) (coe v25) (coe v26)
                                               (coe v28))
                                            (coe C_sv'45'unit_776)
                                            (coe C_sv'45'pair_778 (coe v29) (coe v22))
                                     C_sv'45'lamω'7580'_820 v23 v24 v25 v26 v27 v28 v29
                                       -> coe
                                            d_nf_996 (coe v0) (coe v1) (coe v23)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v24) (coe v25))
                                            (coe v26) (coe v27) (coe v28) (coe C_sv'45'unit_776)
                                            (coe C_sv'45'pair_778 (coe v29) (coe v22))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v13
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v14
                  -> coe du_give_952 (coe C_sv'45'lit_788 (coe v14) (coe v13))
                _ -> coe v10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v11
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_pureSig_878 (coe v11))
                (coe du_give_952 (coe C_sv'45'op_790 (coe v11) (coe v9)))
                (\ v13 -> coe du_unread_948)
         _ -> coe v10)
-- Once.LinCore.CoreOpt.Normalise.label1
d_label1_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  T_Found_892 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_label1_1034 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12
  = du_label1_1034 v0 v1 v5 v6 v7 v10 v11 v12
du_label1_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Found_892 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_label1_1034 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      C_found_910 v8 v9 v10 v11
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v16 v17
               -> coe
                    d_nf_996 (coe v0) (coe v1) (coe v8)
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                       (coe v3))
                    (coe v4) (coe v9) (coe v16) (coe C_sv'45'unit_776)
                    (coe C_sv'45'pair_778 (coe v6) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Normalise.labelω
d_labelω_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  T_Found_892 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_labelω_1052 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12
  = du_labelω_1052 v0 v1 v5 v6 v7 v10 v11 v12
du_labelω_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Found_892 ->
  T_SV_774 ->
  T_SV_774 -> Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_labelω_1052 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      C_found_910 v8 v9 v10 v11
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v16 v17
               -> coe
                    d_nf_996 (coe v0) (coe v1) (coe v8) (coe v2) (coe v3) (coe v4)
                    (coe v9) (coe v16) (coe v6) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Normalise.cap
d_cap_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_cap_1598 ~v0 = du_cap_1598
du_cap_1598 :: Integer
du_cap_1598 = coe (4096 :: Integer)
-- Once.LinCore.CoreOpt.Normalise.normal
d_normal_1608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_774 -> T_SV_774 -> Maybe T_SV_774
d_normal_1608 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (\ v9 -> MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v9))
      (coe
         d_nf_996 v0 (coe du_cap_1598) v1 v2 v3 v4 v5 v6 v7 v8
         (coe du_cap_1598))
